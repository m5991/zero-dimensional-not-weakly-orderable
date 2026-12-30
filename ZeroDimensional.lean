import Mathlib

/-!
# A zero-dimensional metrizable space with a continuous weak selection and no selection for triples

For a Hausdorff space `X` consider the family `[X]ⁿ` of its subsets with exactly `n` points and the
family `F_n(X)` of its nonempty subsets with at most `n` points, with the Vietoris topology. A
continuous selection for such a family `D` is a continuous map `g : D → X` with `g S ∈ S` for every
`S`. A continuous weak selection is a continuous selection for `F_2(X)`.

Main result, `exists_zeroDimensional_space`: there is a metrizable space `X` with a base of clopen
sets such that

* `F_2(X)` has a continuous selection;
* `[X]³` has no continuous selection;
* `X` is not weakly orderable: no linear order on `X` has an order topology that is contained in the
  topology of `X`.

Consequence: `question_48` answers Question 48 in V. Gutev, *Extension of hyperspace selections*,
arXiv:2310.19085v2, in the negative, also for zero-dimensional metrizable spaces.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last
lines print the axioms used.

Sources of the method. The arc space, and the part of this file that treats it, are taken from
https://github.com/m5991/metrizable-not-weakly-orderable (Apache License 2.0). The way in which a
space is lifted to a zero-dimensional one (labels, cuts in two sequences, a section in every
neighbourhood) follows the note `notes/open-problems-survey/metric-dimension-gaps.md` in
https://github.com/DRMacIver/topology-by-example. The injective choice of the labels follows
`results/weak-selections-metrizable` in https://github.com/1337isnot1337/solved-conjectures. No code
was copied from these two repositories.
-/

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `[X]ⁿ`: the subsets of `X` with exactly `n` points. -/
def exactFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.encard = n}

/-- `X` is weakly orderable: there is a linear order whose order topology is contained in the
topology of `X`. -/
def WeaklyOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X

open Topology Filter

/-! ## The proof -/

namespace ZeroDim

/-! ### Neighbourhoods in the hyperspace, and weak selections from relations -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-- A relation that decides every pair of different points and is stable near every such pair gives
a continuous weak selection. -/
theorem hasSelection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') : HasSelection (finiteFamily X 2) := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ?_, hmem⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6

/-! ### Spaces with a rotation of order three -/

theorem isOpen_lt_of_order {Y : Type*} [LinearOrder Y] {u v : X → Y}
    (hu : @Continuous X Y _ (Preorder.topology Y) u)
    (hv : @Continuous X Y _ (Preorder.topology Y) v) :
    IsOpen {p | u p < v p} := by
  let := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  exact isOpen_lt hu hv

section Rotation

variable {g : X → X} (hg : Continuous g) (h3 : ∀ p, g (g (g p)) = p) (hne : ∀ p, g p ≠ p)
include hg h3 hne

/-- A continuous selection for the sets with three points chooses one point from every orbit. -/
theorem exists_section_of_selection [T2Space X] (h : HasSelection (exactFamily X 3)) :
    ∃ A : Set X, IsOpen A ∧ (∀ p, p ∈ A ∨ g p ∈ A ∨ g (g p) ∈ A) ∧ ∀ p, p ∈ A → g p ∉ A := by
  classical
  obtain ⟨f, hf, hfm⟩ := h
  have hne' : ∀ p, g (g p) ≠ p := fun p hp => hne p (by
    have h4 := congrArg g hp
    rw [h3] at h4
    exact h4.symm)
  let S : X → Finset X := fun p => {p, g p, g (g p)}
  have hS : ∀ p, (S p : Set X) ∈ exactFamily X 3 := by
    intro p
    change (S p : Set X).encard = 3
    rw [Set.encard_eq_three]
    exact ⟨p, g p, g (g p), (hne p).symm, (hne' p).symm, (hne (g p)).symm, by simp [S]⟩
  have hSg : ∀ p, S (g p) = S p := by
    intro p
    ext x
    simp only [S, h3 p, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hmem : ∀ p, f (S p) = p ∨ f (S p) = g p ∨ f (S p) = g (g p) := by
    intro p
    have := hfm _ (hS p)
    simpa [S] using this
  refine ⟨{p | f (S p) = p}, ?_, fun p => ?_, fun p hp hp' => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨O₁, V₁, hO₁, hV₁, hpO₁, hpV₁, hd₁⟩ := t2_separation (hne p).symm
    obtain ⟨O₂, V₂, hO₂, hV₂, hpO₂, hpV₂, hd₂⟩ := t2_separation (hne' p).symm
    have h4 : ∀ᶠ B in 𝓝 (S p : Set X), B ∈ exactFamily X 3 → f B ∈ O₁ ∩ O₂ := by
      have h5 := hf _ (hS p)
      have h6 := h5 ((hO₁.inter hO₂).mem_nhds
        (by rw [show f (S p) = p from hp]; exact ⟨hpO₁, hpO₂⟩))
      rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h6
      exact h6
    obtain ⟨W, hW, hpW, h5⟩ := exists_close h4
    have h6 : p ∈ W p := hpW p (by simp [S])
    have h7 : g p ∈ W (g p) := hpW _ (by simp [S])
    have h8 : g (g p) ∈ W (g (g p)) := hpW _ (by simp [S])
    have h9 := hg.continuousAt (x := p)
    have h10 := (hg.comp hg).continuousAt (x := p)
    filter_upwards [(hW p).mem_nhds h6, h9.preimage_mem_nhds ((hW _).mem_nhds h7),
      h10.preimage_mem_nhds ((hW _).mem_nhds h8), h9.preimage_mem_nhds (hV₁.mem_nhds hpV₁),
      h10.preimage_mem_nhds (hV₂.mem_nhds hpV₂)] with q q1 q2 q3 q4 q5
    have h11 : f (S q) ∈ O₁ ∩ O₂ := by
      refine h5 _ ⟨?_, ?_⟩ (hS q)
      · intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_iUnion₂.2 ⟨p, by simp [S], q1⟩
        · exact mem_iUnion₂.2 ⟨g p, by simp [S], q2⟩
        · exact mem_iUnion₂.2 ⟨g (g p), by simp [S], q3⟩
      · intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨q, by simp [S], q1⟩
        · exact ⟨g q, by simp [S], q2⟩
        · exact ⟨g (g q), by simp [S], q3⟩
    rcases hmem q with h12 | h12 | h12
    · exact h12
    · rw [h12] at h11
      exact absurd q4 (Set.disjoint_left.1 hd₁ h11.1)
    · rw [h12] at h11
      exact absurd q5 (Set.disjoint_left.1 hd₂ h11.2)
  · rcases hmem p with h4 | h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl (by change f (S (g p)) = g p; rw [hSg, h4]))
    · exact Or.inr (Or.inr (by change f (S (g (g p))) = g (g p); rw [hSg, hSg, h4]))
  · change f (S (g p)) = g p at hp'
    rw [hSg, show f (S p) = p from hp] at hp'
    exact hne p hp'.symm

/-- So does a linear order whose order topology is coarser than the topology. -/
theorem exists_section_of_order (h : WeaklyOrderable X) :
    ∃ A : Set X, IsOpen A ∧ (∀ p, p ∈ A ∨ g p ∈ A ∨ g (g p) ∈ A) ∧ ∀ p, p ∈ A → g p ∉ A := by
  obtain ⟨o, ho⟩ := h
  have hlt : ∀ {u v : X → X}, Continuous u → Continuous v → IsOpen {p | u p < v p} := by
    intro u v hu hv
    have h4 : ∀ {u : X → X}, Continuous u → @Continuous X X _ (Preorder.topology X) u :=
      fun hu => continuous_le_rng ho hu
    exact isOpen_lt_of_order (h4 hu) (h4 hv)
  have hgg := hg.comp hg
  refine ⟨{p | p < g p} ∩ {p | p < g (g p)}, (hlt continuous_id hg).inter (hlt continuous_id hgg),
    fun p => ?_, fun p hp hp' => ?_⟩
  · have h5 := hne p
    have h6 := hne (g p)
    have h7 := hne (g (g p))
    rw [h3] at h7
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h3]
    rcases lt_or_gt_of_ne h5 with h8 | h8 <;> rcases lt_or_gt_of_ne h6 with h9 | h9 <;>
      rcases lt_or_gt_of_ne h7 with h10 | h10 <;>
      first
        | tauto
        | exact absurd (h10.trans (h9.trans h8)) (lt_irrefl _)
        | exact absurd (h8.trans (h9.trans h10)) (lt_irrefl _)
  · have h5 : g p < g (g (g p)) := hp'.2
    rw [h3] at h5
    exact lt_asymm hp.1 h5

end Rotation

end Topology

/-- A rotation of order three without fixed points. -/
structure IsRotation {X : Type*} [TopologicalSpace X] (g : X → X) : Prop where
  cont : Continuous g
  three : ∀ p, g (g (g p)) = p
  ne : ∀ p, g p ≠ p

/-- `X` splits: there is an open set that contains exactly one point of every orbit. -/
def Splits {X : Type*} [TopologicalSpace X] (g : X → X) : Prop :=
  ∃ A : Set X, IsOpen A ∧ (∀ p, p ∈ A ∨ g p ∈ A ∨ g (g p) ∈ A) ∧ ∀ p, p ∈ A → g p ∉ A

/-- The restriction of a map to an invariant set. -/
def res {E : Type*} {G : E → E} {Y : Set E} (hY : ∀ y ∈ Y, G y ∈ Y) (y : Y) : Y :=
  ⟨G y, hY _ y.2⟩

theorem IsRotation.res {E : Type*} [TopologicalSpace E] {G : E → E} (hG : IsRotation G) {Y : Set E}
    (hY : ∀ y ∈ Y, G y ∈ Y) : IsRotation (res hY) where
  cont := (hG.cont.comp continuous_subtype_val).subtype_mk _
  three y := Subtype.ext (hG.three y)
  ne y h := hG.ne y (congrArg Subtype.val h)

theorem splits_of_sections {E X : Type*} [TopologicalSpace E] [MetrizableSpace E]
    [TopologicalSpace X] {G : E → E} (hG : IsRotation G) {g : X → X} {Y : Set E}
    (hY : ∀ y ∈ Y, G y ∈ Y)
    (hsec : ∀ F : Set E, IsClosed F → (∀ y ∈ Y, y ∉ F) →
      ∃ σ : X → E, Continuous σ ∧ (∀ x, σ (g x) = G (σ x)) ∧ ∀ x, σ x ∉ F)
    (h : Splits (res hY)) : Splits g := by
  obtain ⟨A, hA, h1, h2⟩ := h
  have h2' : ∀ y : Y, y ∈ A → res hY (res hY y) ∉ A := fun y hy hy' => by
    have h3 := h2 _ hy'
    rw [(hG.res hY).three] at h3
    exact h3 hy
  have hAc : IsOpen Aᶜ := by
    have : Aᶜ = res hY ⁻¹' A ∪ (res hY ∘ res hY) ⁻¹' A := by
      ext y
      constructor
      · exact fun hy => (h1 y).resolve_left hy
      · rintro (hy | hy) hy'
        · exact h2 y hy' hy
        · exact h2' y hy' hy
    rw [this]
    have hc := (hG.res hY).cont
    exact (hA.preimage hc).union (hA.preimage (hc.comp hc))
  have hA1 : IsClosed A := ⟨hAc⟩
  have hA2 : IsClosed Aᶜ := ⟨by rwa [compl_compl]⟩
  have key : ∀ S : Set Y, IsClosed S →
      Disjoint (closure (Subtype.val '' S : Set E)) (Subtype.val '' Sᶜ) := by
    intro S hS
    rw [Set.disjoint_left]
    rintro _ hz ⟨y, hy, rfl⟩
    exact hy (hS.closure_subset (closure_subtype.2 hz))
  have h3 : Disjoint (closure (Subtype.val '' A : Set E)) (Subtype.val '' Aᶜ) := key A hA1
  have h4 : Disjoint (Subtype.val '' A : Set E) (closure (Subtype.val '' Aᶜ)) := by
    have := key Aᶜ hA2
    rw [compl_compl] at this
    exact this.symm
  let := metrizableSpaceMetric E
  obtain ⟨V, W, hV, hW, hAV, hAW, hVW⟩ :=
    separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal h3 h4)
  have hGG := hG.cont.comp hG.cont
  set U : Set E := V ∩ (G ⁻¹' W ∩ (G ∘ G) ⁻¹' W) with hU
  have hUo : IsOpen U := hV.inter ((hW.preimage hG.cont).inter (hW.preimage hGG))
  have hAU : ∀ y : Y, y ∈ A → (y : E) ∈ U := fun y hy =>
    ⟨hAV ⟨y, hy, rfl⟩, hAW ⟨res hY y, h2 y hy, rfl⟩, hAW ⟨res hY (res hY y), h2' y hy, rfl⟩⟩
  have hO : IsOpen (U ∪ (G ⁻¹' U ∪ (G ∘ G) ⁻¹' U)) :=
    hUo.union ((hUo.preimage hG.cont).union (hUo.preimage hGG))
  obtain ⟨σ, hσ, hσg, hσF⟩ := hsec (U ∪ (G ⁻¹' U ∪ (G ∘ G) ⁻¹' U))ᶜ hO.isClosed_compl
    (fun y hy hy' => hy' (by
      rcases h1 ⟨y, hy⟩ with h | h | h
      · exact Or.inl (hAU _ h)
      · exact Or.inr (Or.inl (hAU _ h))
      · exact Or.inr (Or.inr (hAU _ h))))
  refine ⟨σ ⁻¹' U, hUo.preimage hσ, fun x => ?_, fun x hx hx' => ?_⟩
  · have h5 := not_not.1 (hσF x)
    simp only [Set.mem_preimage, hσg]
    exact h5
  · have h5 : G (σ x) ∈ W := hx.2.1
    have h6 : σ (g x) ∈ V := hx'.1
    rw [hσg] at h6
    exact Set.disjoint_left.1 hVW h6 h5

/-! ### Labels -/

/-- The levels of the set of labels: `P ⊕ ℕ`, its power set, and so on. -/
def Level (P : Type) : ℕ → Type
  | 0 => P ⊕ ℕ
  | n + 1 => Set (Level P n)

/-- The set of labels. -/
def Label (P : Type) : Type := Σ n, Level P n

instance (P : Type) : TopologicalSpace (Label P) := ⊥
instance (P : Type) : DiscreteTopology (Label P) := ⟨rfl⟩

variable {P : Type}

/-- The labels of level zero. -/
def Label.ofSum (x : P ⊕ ℕ) : Label P := ⟨0, x⟩

theorem Label.ofSum_injective : Function.Injective (Label.ofSum (P := P)) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

instance : Infinite (Label P) :=
  Infinite.of_injective (fun n : ℕ => Label.ofSum (Sum.inr n))
    (Label.ofSum_injective.comp Sum.inr_injective)

/-- A set of labels is coded by a sequence of labels: its part in level `n` is one label of level
`n + 1`. -/
def codeSet (A : Set (Label P)) : ℕ → Label P := fun n => ⟨n + 1, {d : Level P n | ⟨n, d⟩ ∈ A}⟩

theorem codeSet_injective : Function.Injective (codeSet (P := P)) := by
  intro A B h
  ext ⟨n, d⟩
  exact Set.ext_iff.1 (eq_of_heq (Sigma.mk.inj (congrFun h n)).2) d

/-- The first `n` entries of the first `n` sequences. -/
def pattern (n : ℕ) (s : ℕ → ℕ → Label P) : List (List (Label P)) :=
  List.ofFn fun i : Fin n => List.ofFn fun k : Fin n => s i k

theorem eq_of_pattern {m n : ℕ} {s t : ℕ → ℕ → Label P} (h : pattern m s = pattern n t) :
    m = n ∧ ∀ i < m, ∀ k < m, s i k = t i k := by
  have h1 : m = n := by simpa [pattern] using congrArg List.length h
  subst h1
  refine ⟨rfl, fun i hi k hk => ?_⟩
  have h2 := congrFun (List.ofFn_injective h) ⟨i, hi⟩
  exact congrFun (List.ofFn_injective h2) ⟨k, hk⟩

theorem exists_embedding (P : Type) :
    ∃ j : P × List (List (Label P)) → Label P, Function.Injective j := by
  have h1 : Cardinal.mk P ≤ Cardinal.mk (Label P) :=
    Cardinal.mk_le_of_injective (Label.ofSum_injective.comp Sum.inl_injective)
  have h2 : Cardinal.mk (P × List (List (Label P))) ≤ Cardinal.mk (Label P) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_list_eq_mk,
      Cardinal.mk_list_eq_mk]
    calc Cardinal.mk P * Cardinal.mk (Label P)
        ≤ Cardinal.mk (Label P) * Cardinal.mk (Label P) := by gcongr
      _ = Cardinal.mk (Label P) := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)
  obtain ⟨j⟩ := h2
  exact ⟨j, j.injective⟩

/-- **Lemma 1.** The families of closed sets of sequences of sequences of labels are coded by
sequences of labels. -/
theorem exists_code (P : Type) : ∃ code : (P → Set (ℕ → ℕ → Label P)) → (ℕ → Label P),
    ∀ R R' : P → Set (ℕ → ℕ → Label P), (∀ p, IsClosed (R p)) → (∀ p, IsClosed (R' p)) →
      code R = code R' → R = R' := by
  obtain ⟨j, hj⟩ := exists_embedding P
  let tr : (P → Set (ℕ → ℕ → Label P)) → Set (Label P) :=
    fun R => {d | ∃ p n s, s ∈ R p ∧ d = j (p, pattern n s)}
  have key : ∀ R R' : P → Set (ℕ → ℕ → Label P), (∀ p, IsClosed (R' p)) → tr R ⊆ tr R' →
      ∀ p, R p ⊆ R' p := by
    intro R R' hR' h p s hs
    have h1 : ∀ n, ∃ t ∈ R' p, ∀ i < n, ∀ k < n, s i k = t i k := by
      intro n
      obtain ⟨p', n', t, ht, he⟩ := h ⟨p, n, s, hs, rfl⟩
      have h2 := hj he
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact ⟨t, ht, (eq_of_pattern h2).2⟩
    choose t ht hst using h1
    refine (hR' p).mem_of_tendsto (b := atTop) (f := t) ?_ (Eventually.of_forall ht)
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max i k)] with n hn
    exact hst n i ((le_max_left _ _).trans_lt hn) k ((le_max_right _ _).trans_lt hn)
  refine ⟨fun R => codeSet (tr R), fun R R' hR hR' h => ?_⟩
  have h1 : tr R = tr R' := codeSet_injective h
  funext p
  exact Subset.antisymm (key R R' hR' h1.subset p) (key R' R hR h1.symm.subset p)

/-- The set of the codes of all families that have their own code as a first sequence. -/
def Diag (code : (P → Set (ℕ → ℕ → Label P)) → (ℕ → Label P)) : Set (ℕ → Label P) :=
  {c | ∃ R : P → Set (ℕ → ℕ → Label P), (∀ p, IsClosed (R p)) ∧ code R = c ∧
    ∃ p, ∃ s ∈ R p, s 0 = c}

theorem exists_not_mem_diag {code : (P → Set (ℕ → ℕ → Label P)) → (ℕ → Label P)}
    (hcode : ∀ R R' : P → Set (ℕ → ℕ → Label P), (∀ p, IsClosed (R p)) →
      (∀ p, IsClosed (R' p)) → code R = code R' → R = R')
    {R : P → Set (ℕ → ℕ → Label P)} (hR : ∀ p, IsClosed (R p))
    (h : ∀ p, ∀ s ∈ R p, s 0 ∉ Diag code) :
    ∃ c ∉ Diag code, ∀ p, ∀ s ∈ R p, s 0 ≠ c := by
  have h1 : code R ∉ Diag code := by
    rintro ⟨R', hR', h2, p, s, hs, h3⟩
    obtain rfl := hcode R' R hR' hR h2
    exact h p s hs (by rw [h3]; exact ⟨R', hR', rfl, p, s, hs, h3⟩)
  exact ⟨code R, h1, fun p s hs h2 => h p s hs (by
    rw [h2]
    exact ⟨R, hR, rfl, p, s, hs, h2⟩)⟩

/-! ### The hedgehog -/

/-- The point at height `u` on the spine `c`. All points at height zero have distance zero. -/
structure Hed (C : Type) where
  u : ℝ
  c : C

open Classical in
noncomputable instance (C : Type) : PseudoMetricSpace (Hed C) where
  dist p q := if p.c = q.c then |p.u - q.u| else |p.u| + |q.u|
  dist_self p := by simp
  dist_comm p q := by
    by_cases h : p.c = q.c
    · rw [ite_eq_left h, ite_eq_left h.symm, abs_sub_comm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]
  dist_triangle p q s := by
    have h1 := abs_sub_le p.u q.u s.u
    have h2 := abs_sub p.u s.u
    have h3 : |p.u| ≤ |p.u - q.u| + |q.u| := by
      have := abs_add_le (p.u - q.u) q.u
      rwa [sub_add_cancel] at this
    have h4 : |s.u| ≤ |q.u - s.u| + |q.u| := by
      have := abs_add_le (s.u - q.u) q.u
      rwa [sub_add_cancel, abs_sub_comm] at this
    have h5 := abs_nonneg q.u
    by_cases hpq : p.c = q.c <;> by_cases hqs : q.c = s.c
    · rw [ite_eq_left hpq, ite_eq_left hqs, ite_eq_left (hpq.trans hqs)]
      exact h1
    · rw [ite_eq_left hpq, ite_eq_right hqs, ite_eq_right (hpq ▸ hqs)]
      linarith
    · rw [ite_eq_right hpq, ite_eq_left hqs, ite_eq_right (hqs ▸ hpq)]
      linarith
    · rw [ite_eq_right hpq, ite_eq_right hqs]
      split_ifs <;> linarith

theorem Hed.dist_of_eq {C : Type} {p q : Hed C} (h : p.c = q.c) : dist p q = |p.u - q.u| :=
  ite_eq_left h

open Classical in
theorem Hed.dist_le {C : Type} (p q : Hed C) : dist p q ≤ |p.u| + |q.u| := by
  change (if p.c = q.c then |p.u - q.u| else |p.u| + |q.u|) ≤ _
  split_ifs
  · exact abs_sub _ _
  · exact le_rfl

theorem Hed.eq_of_dist_lt {C : Type} {p q : Hed C} (h : dist p q < |q.u|) : p.c = q.c := by
  by_contra hne
  have h1 : dist p q = |p.u| + |q.u| := ite_eq_right hne
  rw [h1] at h
  linarith [abs_nonneg p.u]

/-! ### The labelled space -/

/-- The set `X × Cᴺ` for `C = Lᴺ`. Its topology depends on the functions `u i`. -/
@[ext]
structure Lab (X L : Type) (u : ℕ → X → ℝ) where
  x : X
  a : ℕ → ℕ → L

namespace Lab

variable {X L : Type} {u : ℕ → X → ℝ}

/-- The coordinates that define the topology. -/
def co (y : Lab X L u) : X × (ℕ → ℕ → L) × (ℕ → Hed (ℕ → L)) :=
  (y.x, y.a, fun i => ⟨u i y.x, y.a i⟩)

variable [TopologicalSpace X] [TopologicalSpace L] [DiscreteTopology L]

noncomputable instance : TopologicalSpace (Lab X L u) :=
  TopologicalSpace.induced co inferInstance

omit [DiscreteTopology L] in
theorem isInducing_co : IsInducing (co (X := X) (L := L) (u := u)) := ⟨rfl⟩

omit [DiscreteTopology L] in
theorem continuous_x : Continuous (x : Lab X L u → X) :=
  continuous_fst.comp isInducing_co.continuous

omit [DiscreteTopology L] in
theorem continuous_a : Continuous (a : Lab X L u → ℕ → ℕ → L) :=
  (continuous_fst.comp continuous_snd).comp isInducing_co.continuous

omit [DiscreteTopology L] in
theorem continuous_hed (i : ℕ) : Continuous fun y : Lab X L u => (⟨u i y.x, y.a i⟩ : Hed (ℕ → L)) :=
  (continuous_apply i).comp ((continuous_snd.comp continuous_snd).comp isInducing_co.continuous)

omit [DiscreteTopology L] in
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → Lab X L u} :
    Continuous f ↔ Continuous (fun z => (f z).x) ∧ Continuous (fun z => (f z).a) ∧
      ∀ i, Continuous fun z => (⟨u i (f z).x, (f z).a i⟩ : Hed (ℕ → L)) := by
  rw [isInducing_co.continuous_iff, continuous_prodMk, continuous_prodMk]
  exact and_congr Iff.rfl (and_congr Iff.rfl continuous_pi_iff)

instance [MetrizableSpace X] : MetrizableSpace (Lab X L u) := by
  have h1 : PseudoMetrizableSpace (Lab X L u) := isInducing_co.pseudoMetrizableSpace
  have h2 : T2Space (Lab X L u) :=
    T2Space.of_injective_continuous (f := fun y : Lab X L u => (y.x, y.a))
      (fun y z h => Lab.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      (continuous_x.prodMk continuous_a)
  infer_instance

end Lab

/-! ### Zero-dimensional maps -/

/-- The topology of `Y` is generated by the clopen sets of `Y` and the preimages of the open sets
of `X`. -/
def ClopenOver {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : Y → X) : Prop :=
  ∀ y, ∀ O ∈ 𝓝 y, ∃ W : Set Y, IsClopen W ∧ y ∈ W ∧ ∃ V ∈ 𝓝 (π y), W ∩ π ⁻¹' V ⊆ O

section ClopenOver

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The filter generated by the clopen neighbourhoods and the preimages of neighbourhoods. -/
def nbhd (π : Y → X) (y : Y) : Filter Y :=
  (⨅ W : {W : Set Y // IsClopen W ∧ y ∈ W}, 𝓟 W.1) ⊓ comap π (𝓝 (π y))

theorem clopen_mem_nbhd (π : Y → X) {y : Y} {W : Set Y} (hW : IsClopen W) (hy : y ∈ W) :
    W ∈ nbhd π y :=
  mem_inf_of_left (mem_iInf_of_mem (⟨W, hW, hy⟩ : {W : Set Y // IsClopen W ∧ y ∈ W})
    (mem_principal_self W))

theorem tendsto_nbhd (π : Y → X) (y : Y) : Tendsto π (nbhd π y) (𝓝 (π y)) :=
  tendsto_comap.mono_left inf_le_right

theorem clopenOver_of_le {π : Y → X} (h : ∀ y, nbhd π y ≤ 𝓝 y) : ClopenOver π := by
  intro y O hO
  obtain ⟨T, hT, V', hV', rfl⟩ := mem_inf_iff.1 (h y hO)
  have hne : Nonempty {W : Set Y // IsClopen W ∧ y ∈ W} := ⟨⟨univ, isClopen_univ, mem_univ y⟩⟩
  rw [mem_iInf_of_directed] at hT
  · obtain ⟨⟨W, hW, hy⟩, hWT⟩ := hT
    obtain ⟨V, hV, hVV'⟩ := hV'
    exact ⟨W, hW, hy, V, hV, inter_subset_inter hWT hVV'⟩
  · rintro ⟨W, hW, hy⟩ ⟨W', hW', hy'⟩
    exact ⟨⟨W ∩ W', hW.inter hW', hy, hy'⟩, principal_mono.2 inter_subset_left,
      principal_mono.2 inter_subset_right⟩

theorem ClopenOver.comp {ρ : Z → Y} {π : Y → X} (hρ : ClopenOver ρ) (hπ : ClopenOver π)
    (hc : Continuous ρ) : ClopenOver (π ∘ ρ) := by
  intro z O hO
  obtain ⟨W, hW, hz, V, hV, h1⟩ := hρ z O hO
  obtain ⟨W', hW', hz', V', hV', h2⟩ := hπ (ρ z) V hV
  exact ⟨W ∩ ρ ⁻¹' W', hW.inter (hW'.preimage hc), ⟨hz, hz'⟩, V', hV',
    fun w hw => h1 ⟨hw.1.1, h2 ⟨hw.1.2, hw.2⟩⟩⟩

end ClopenOver

/-! ### The first lift -/

/-- A sequence can be chosen one term after the other if the condition on each term depends only on
the earlier terms. -/
theorem exists_seq {α : Type*} [Inhabited α] (good : α → Prop) (Q : ℕ → (ℕ → α) → α → Prop)
    (hQ : ∀ i a a' c, (∀ j < i, a j = a' j) → Q i a c → Q i a' c)
    (step : ∀ i a, (∀ j < i, good (a j)) → ∃ c, good c ∧ Q i a c) :
    ∃ a : ℕ → α, ∀ i, good (a i) ∧ Q i a (a i) := by
  classical
  have h1 : ∀ i (a : ℕ → α), ∃ c, (∀ j < i, good (a j)) → good c ∧ Q i a c := by
    intro i a
    by_cases h : ∀ j < i, good (a j)
    · obtain ⟨c, hc⟩ := step i a h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨default, fun h' => absurd h' h⟩
  choose f hf using h1
  let a : ℕ → α := fun i => Nat.strongRec (motive := fun _ => α)
    (fun i ih => f i (fun j => if h : j < i then ih j h else default)) i
  have ha : ∀ i, a i = f i (fun j => if j < i then a j else default) := by
    intro i
    change Nat.strongRec (motive := fun _ => α) _ i = _
    rw [Nat.strongRec_eq]
    congr 1
  refine ⟨a, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h2 := hf i (fun j => if j < i then a j else default) (fun j hj => by
      simp only [hj, ite_true]
      exact (ih j hj).1)
    rw [← ha] at h2
    exact ⟨h2.1, hQ i _ _ _ (fun j hj => by simp [hj]) h2.2⟩

/-- The sequence `s`, moved by `i` places, after the first `i` terms of `a`. -/
def splice {α : Type*} (i : ℕ) (a s : ℕ → α) : ℕ → α := fun j => if j < i then a j else s (j - i)

theorem continuous_hed_of_zero {Z C : Type} [TopologicalSpace Z] {f : Z → Hed C}
    (h : ∀ z, (f z).u = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.congr fun w => ?_
  refine le_antisymm dist_nonneg ((Hed.dist_le _ _).trans ?_)
  rw [h, h, abs_zero, add_zero]

theorem exists_lift {X : Type} [TopologicalSpace X] [MetrizableSpace X] {g : X → X}
    (hg : IsRotation g) (u : ℕ → X → ℝ) (S : ℕ → Set X) (hu : ∀ i, Continuous (u i))
    (hu0 : ∀ i x, 0 ≤ u i x) (hug : ∀ i x, u i (g x) = u i x) (hSg : ∀ i x, g x ∈ S i ↔ x ∈ S i)
    (hcl : ∀ i x, x ∈ closure {x | 0 < u i x} → 0 < u i x ∨ x ∈ S i)
    (hSS : ∀ i j x, x ∈ S i → x ∈ S j → i = j) (hSu : ∀ i j x, x ∈ S i → i ≤ j → u j x = 0)
    (hns : ¬ Splits g) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MetrizableSpace Y) (g' : Y → Y) (π : Y → X),
      IsRotation g' ∧ ¬ Splits g' ∧ Continuous π ∧ (∀ y, π (g' y) = g (π y)) ∧ ClopenOver π ∧
      ∀ i y, 0 < u i (π y) → ∃ W : Set Y, IsClopen W ∧ y ∈ W ∧ ∀ z ∈ W, 0 < u i (π z) := by
  obtain ⟨code, hcode⟩ := exists_code X
  set B : Set (ℕ → Label X) := Diag code with hB
  let G : Lab X (Label X) u → Lab X (Label X) u := fun y => ⟨g y.x, y.a⟩
  have hG : IsRotation G := by
    refine ⟨Lab.continuous_iff.2 ⟨hg.cont.comp Lab.continuous_x, Lab.continuous_a, fun i => ?_⟩,
      fun y => Lab.ext (hg.three y.x) rfl, fun y h => hg.ne y.x (congrArg Lab.x h)⟩
    simpa only [G, hug] using Lab.continuous_hed (X := X) (L := Label X) (u := u) i
  let T : Set (Lab X (Label X) u) :=
    {y | ∀ i, (y.x ∈ S i → y.a i ∈ B) ∧ (0 < u i y.x → y.a i ∉ B)}
  have hT : ∀ y ∈ T, G y ∈ T := fun y hy i =>
    ⟨fun h => (hy i).1 ((hSg i y.x).1 h), fun h => (hy i).2 (by rwa [← hug])⟩
  -- every neighbourhood of `T` contains a section
  have hsec : ∀ F : Set (Lab X (Label X) u), IsClosed F → (∀ y ∈ T, y ∉ F) →
      ∃ σ : X → Lab X (Label X) u, Continuous σ ∧ (∀ x, σ (g x) = G (σ x)) ∧ ∀ x, σ x ∉ F := by
    intro F hF hFT
    have hsp : ∀ i (a : ℕ → ℕ → Label X) x, x ∈ S i →
        Continuous fun s : ℕ → ℕ → Label X => (⟨x, splice i a s⟩ : Lab X (Label X) u) := by
      intro i a x hx
      have h1 : ∀ j, Continuous fun s : ℕ → ℕ → Label X => splice i a s j := by
        intro j
        by_cases hj : j < i
        · simpa only [splice, hj, ite_true] using continuous_const
        · simpa only [splice, hj, ite_false] using continuous_apply (j - i)
      refine Lab.continuous_iff.2 ⟨continuous_const, continuous_pi h1, fun j => ?_⟩
      by_cases hj : j < i
      · simpa only [splice, hj, ite_true] using continuous_const
      · exact continuous_hed_of_zero fun s => hSu i j x hx (not_lt.1 hj)
    have hstep : ∀ i (a : ℕ → ℕ → Label X), (∀ j < i, a j ∉ B) → ∃ c, c ∉ B ∧ ∀ x ∈ S i,
        ∀ s : ℕ → ℕ → Label X, s 0 = c → (⟨x, splice i a s⟩ : Lab X (Label X) u) ∉ F := by
      intro i a ha
      obtain ⟨c, hc, h⟩ := exists_not_mem_diag hcode
        (R := fun x => {s | x ∈ S i ∧ (⟨x, splice i a s⟩ : Lab X (Label X) u) ∈ F})
        (fun x => by
          by_cases hx : x ∈ S i
          · have h1 : {s : ℕ → ℕ → Label X |
                x ∈ S i ∧ (⟨x, splice i a s⟩ : Lab X (Label X) u) ∈ F} =
                (fun s => (⟨x, splice i a s⟩ : Lab X (Label X) u)) ⁻¹' F := by
              ext s
              exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
            rw [h1]
            exact hF.preimage (hsp i a x hx)
          · have h1 : {s : ℕ → ℕ → Label X |
                x ∈ S i ∧ (⟨x, splice i a s⟩ : Lab X (Label X) u) ∈ F} =
                ∅ := by
              ext s
              exact ⟨fun h => hx h.1, fun h => absurd h (Set.notMem_empty _)⟩
            rw [h1]
            exact isClosed_empty)
        (fun x s hs h0 => by
          refine hFT _ (fun j => ⟨fun hj => ?_, fun hj => ?_⟩) hs.2
          · obtain rfl := hSS i j x hs.1 hj
            simpa only [splice, lt_irrefl, ite_false, Nat.sub_self] using h0
          · by_cases hji : j < i
            · simpa only [splice, hji, ite_true] using ha j hji
            · exact absurd (hSu i j x hs.1 (not_lt.1 hji)) hj.ne')
      exact ⟨c, hc, fun x hx s hs hsF => h x s ⟨hx, hsF⟩ hs⟩
    have : Inhabited (ℕ → Label X) := ⟨fun _ => Label.ofSum (Sum.inr 0)⟩
    obtain ⟨a, ha⟩ := exists_seq (fun c => c ∉ B)
      (fun i a c => ∀ x ∈ S i, ∀ s : ℕ → ℕ → Label X, s 0 = c →
        (⟨x, splice i a s⟩ : Lab X (Label X) u) ∉ F)
      (fun i a a' c h hQ x hx s hs => by
        have h1 : splice i a' s = splice i a s := by
          funext j
          by_cases hj : j < i
          · simp only [splice, hj, ite_true, h j hj]
          · simp only [splice, hj, ite_false]
        rw [h1]
        exact hQ x hx s hs) hstep
    refine ⟨fun x => ⟨x, a⟩, Lab.continuous_iff.2 ⟨continuous_id, continuous_const, fun i => ?_⟩,
      fun x => rfl, fun x hx => ?_⟩
    · rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun z => |u i z - u i x|) (𝓝 x) (𝓝 0) := by
        have := ((hu i).tendsto x).sub_const (u i x)
        rw [sub_self] at this
        simpa using this.abs
      exact h1.congr fun z =>
        (Hed.dist_of_eq (p := (⟨u i z, a i⟩ : Hed (ℕ → Label X))) (q := ⟨u i x, a i⟩) rfl).symm
    · by_cases h : ∃ i, x ∈ S i
      · obtain ⟨i, hi⟩ := h
        have h1 := (ha i).2 x hi (fun k => a (i + k)) (by simp)
        have h2 : splice i a (fun k => a (i + k)) = a := by
          funext j
          by_cases hj : j < i
          · simp only [splice, hj, ite_true]
          · simp only [splice, hj, ite_false, Nat.add_sub_cancel' (not_lt.1 hj)]
        rw [h2] at h1
        exact h1 hx
      · push Not at h
        exact hFT ⟨x, a⟩ (fun i => ⟨fun hi => absurd hi (h i), fun _ => (ha i).1⟩) hx
  -- the sheets
  have hsheet : ∀ i (y : T), 0 < u i y.1.x →
      IsClopen {z : T | 0 < u i z.1.x ∧ z.1.a i = y.1.a i} := by
    intro i y hy
    constructor
    · refine isClosed_of_closure_subset fun z hz => ?_
      have h1 : z.1.a i = y.1.a i := by
        have h2 : IsClosed {z : T | z.1.a i = y.1.a i} :=
          isClosed_eq ((continuous_apply i).comp (Lab.continuous_a.comp continuous_subtype_val))
            continuous_const
        exact closure_minimal (fun w (hw : w ∈ {z : T | 0 < u i z.1.x ∧ z.1.a i = y.1.a i}) => hw.2)
          h2 hz
      have h2 : z.1.x ∈ closure {x | 0 < u i x} := by
        have h3 : Continuous fun z : T => z.1.x := Lab.continuous_x.comp continuous_subtype_val
        refine closure_mono ?_ (image_closure_subset_closure_image h3 ⟨z, hz, rfl⟩)
        rintro _ ⟨w, hw, rfl⟩
        exact hw.1
      rcases hcl i _ h2 with h3 | h3
      · exact ⟨h3, h1⟩
      · exact absurd (h1 ▸ (z.2 i).1 h3) ((y.2 i).2 hy)
    · rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hza⟩
      have h1 : Continuous fun z : T => (⟨u i z.1.x, z.1.a i⟩ : Hed (ℕ → Label X)) :=
        (Lab.continuous_hed i).comp continuous_subtype_val
      filter_upwards [h1.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hz)] with w hw
      have h2 : dist (⟨u i w.1.x, w.1.a i⟩ : Hed (ℕ → Label X)) ⟨u i z.1.x, z.1.a i⟩ <
        u i z.1.x := hw
      have h3 : w.1.a i = z.1.a i := Hed.eq_of_dist_lt (h2.trans_le (le_abs_self _))
      rw [Hed.dist_of_eq h3] at h2
      refine ⟨?_, h3.trans hza⟩
      have h4 := (abs_lt.1 h2).1
      change - u i z.1.x < u i w.1.x - u i z.1.x at h4
      linarith
  refine ⟨T, inferInstance, inferInstance, res hT, fun y => y.1.x, hG.res hT,
    fun h => hns (splits_of_sections hG hT hsec h), Lab.continuous_x.comp continuous_subtype_val,
    fun y => rfl, ?_, fun i y hy => ⟨_, hsheet i y hy, ⟨hy, rfl⟩, fun z hz => hz.1⟩⟩
  refine clopenOver_of_le fun y => ?_
  rw [(Lab.isInducing_co.comp IsInducing.subtypeVal).nhds_eq_comap, ← tendsto_iff_comap]
  have hx := tendsto_nbhd (fun y : T => y.1.x) y
  refine Tendsto.prodMk_nhds hx (Tendsto.prodMk_nhds ?_ ?_)
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
    refine tendsto_const_nhds.congr' ?_
    have h1 : Continuous fun z : T => z.1.a i k := (continuous_apply k).comp
      ((continuous_apply i).comp (Lab.continuous_a.comp continuous_subtype_val))
    filter_upwards [clopen_mem_nbhd (fun y : T => y.1.x) (y := y)
      ((isClopen_discrete {y.1.a i k}).preimage h1) rfl] with z hz
    exact (show z.1.a i k = y.1.a i k from hz).symm
  · refine tendsto_pi_nhds.2 fun i => ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have hui : Tendsto (fun z : T => u i z.1.x) (nbhd (fun y : T => y.1.x) y) (𝓝 (u i y.1.x)) :=
      ((hu i).tendsto _).comp hx
    by_cases hi : 0 < u i y.1.x
    · have h1 : Tendsto (fun z : T => |u i z.1.x - u i y.1.x|) (nbhd (fun y : T => y.1.x) y)
          (𝓝 0) := by
        have := hui.sub_const (u i y.1.x)
        rw [sub_self] at this
        simpa using this.abs
      refine h1.congr' ?_
      filter_upwards [clopen_mem_nbhd (fun y : T => y.1.x) (hsheet i y hi) ⟨hi, rfl⟩] with z hz
      exact (Hed.dist_of_eq (p := (⟨u i z.1.x, z.1.a i⟩ : Hed (ℕ → Label X)))
        (q := ⟨u i y.1.x, y.1.a i⟩) hz.2).symm
    · have h0 : u i y.1.x = 0 := le_antisymm (not_lt.1 hi) (hu0 i _)
      rw [h0] at hui
      refine squeeze_zero (fun _ => dist_nonneg) (fun z => Hed.dist_le _ _) ?_
      have h1 := hui.abs.add_const |u i y.1.x|
      rw [h0, abs_zero, add_zero] at h1
      rw [h0, abs_zero]
      exact h1

/-! ### The second lift -/

theorem exists_injective_lift {X : Type} [TopologicalSpace X] [MetrizableSpace X] {g : X → X}
    (hg : IsRotation g) (hns : ¬ Splits g) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : DiscreteTopology L) (Y : Type)
      (_ : TopologicalSpace Y) (_ : MetrizableSpace Y) (g' : Y → Y) (π : Y → X) (c : Y → ℕ → L),
      IsRotation g' ∧ ¬ Splits g' ∧ Continuous π ∧ (∀ y, π (g' y) = g (π y)) ∧ ClopenOver π ∧
      Continuous c ∧ (∀ y z, π y = π z → c y = c z → y = z) ∧
      ∀ y z, c y = c z → π z = π y ∨ π z = g (π y) ∨ π z = g (g (π y)) := by
  obtain ⟨code, hcode⟩ := exists_code X
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hns ⟨∅, isOpen_empty, fun p => h.elim p, fun p => h.elim p⟩
  have hw : ∀ c : ℕ → Label X, ∃ x : X, ∀ R : X → Set (ℕ → ℕ → Label X), (∀ p, IsClosed (R p)) →
      code R = c → (∃ p, ∃ s ∈ R p, s 0 = c) → ∃ s ∈ R x, s 0 = c := by
    intro c
    by_cases h : ∃ R : X → Set (ℕ → ℕ → Label X), (∀ p, IsClosed (R p)) ∧ code R = c ∧
        ∃ p, ∃ s ∈ R p, s 0 = c
    · obtain ⟨R, hR, h1, p, s, hs, h2⟩ := h
      refine ⟨p, fun R' hR' h3 _ => ?_⟩
      obtain rfl := hcode R R' hR hR' (h1.trans h3.symm)
      exact ⟨s, hs, h2⟩
    · exact ⟨Classical.arbitrary X, fun R hR h1 h2 => absurd ⟨R, hR, h1, h2⟩ h⟩
  choose w hw using hw
  let G : X × (ℕ → Label X) → X × (ℕ → Label X) := fun y => (g y.1, y.2)
  have hG : IsRotation G := ⟨(hg.cont.comp continuous_fst).prodMk continuous_snd,
    fun y => Prod.ext (hg.three y.1) rfl, fun y h => hg.ne y.1 (congrArg Prod.fst h)⟩
  let T : Set (X × (ℕ → Label X)) :=
    {y | y.1 = w y.2 ∨ y.1 = g (w y.2) ∨ y.1 = g (g (w y.2))}
  have hT : ∀ y ∈ T, G y ∈ T := by
    rintro y (h | h | h)
    · exact Or.inr (Or.inl (congrArg g h))
    · exact Or.inr (Or.inr (congrArg g h))
    · exact Or.inl ((congrArg g h).trans (hg.three _))
  have hsec : ∀ F : Set (X × (ℕ → Label X)), IsClosed F → (∀ y ∈ T, y ∉ F) →
      ∃ σ : X → X × (ℕ → Label X), Continuous σ ∧ (∀ x, σ (g x) = G (σ x)) ∧ ∀ x, σ x ∉ F := by
    intro F hF hFT
    let R : X → Set (ℕ → ℕ → Label X) := fun x => (fun s => (x, s 0)) ⁻¹' F
    have hR : ∀ x, IsClosed (R x) := fun x =>
      hF.preimage (continuous_const.prodMk (continuous_apply 0))
    refine ⟨fun x => (x, code R), continuous_id.prodMk continuous_const, fun x => rfl,
      fun x hx => ?_⟩
    obtain ⟨s, hs, h1⟩ := hw (code R) R hR rfl ⟨x, fun _ => code R, hx, rfl⟩
    refine hFT (w (code R), code R) (Or.inl rfl) ?_
    rw [← h1]
    rw [← h1] at hs
    exact hs
  have hπ : Continuous fun y : T => y.1.1 := continuous_fst.comp continuous_subtype_val
  have hc : Continuous fun y : T => y.1.2 := continuous_snd.comp continuous_subtype_val
  refine ⟨Label X, inferInstance, inferInstance, T, inferInstance, inferInstance, res hT,
    fun y => y.1.1, fun y => y.1.2, hG.res hT, fun h => hns (splits_of_sections hG hT hsec h), hπ,
    fun y => rfl, ?_, hc, fun y z h1 h2 => Subtype.ext (Prod.ext h1 h2), fun y z h => ?_⟩
  · refine clopenOver_of_le fun y => ?_
    rw [IsInducing.subtypeVal.nhds_eq_comap, ← tendsto_iff_comap]
    refine Tendsto.prodMk_nhds (tendsto_nbhd (fun y : T => y.1.1) y) ?_
    refine tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [clopen_mem_nbhd (fun y : T => y.1.1) (y := y)
      ((isClopen_discrete {y.1.2 k}).preimage ((continuous_apply k).comp hc)) rfl] with z hz
    exact (show z.1.2 k = y.1.2 k from hz).symm
  · have h1 := y.2
    have h2 := z.2
    change y.1.1 = w y.1.2 ∨ y.1.1 = g (w y.1.2) ∨ y.1.1 = g (g (w y.1.2)) at h1
    change z.1.1 = w z.1.2 ∨ z.1.1 = g (w z.1.2) ∨ z.1.1 = g (g (w z.1.2)) at h2
    change y.1.2 = z.1.2 at h
    rw [← h] at h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp only [h1, h2, hg.three] <;>
      simp

/-! ### The cuts -/

/-- The scale of the cuts of stage `m`. -/
noncomputable def scale (θ : ℝ) (m : ℕ) (x : ℝ) : ℝ := 5 ^ (m + 1) * x - θ

/-- The open set of stage `m`: the open unit intervals `(k, k + 1)` with `k ≡ 1, 2, 3 mod 5`. -/
def cutU (θ : ℝ) (m : ℕ) : Set ℝ :=
  {x | ∃ k : ℤ, (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3) ∧ k < scale θ m x ∧ scale θ m x < k + 1}

/-- The cut of stage `m`: the integers that are not divisible by five. -/
def cutS (θ : ℝ) (m : ℕ) : Set ℝ := {x | ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ scale θ m x = k}

theorem continuous_scale (θ : ℝ) (m : ℕ) : Continuous (scale θ m) := by
  unfold scale
  fun_prop

/-- The part of the line between `k` and `k + 1`. -/
def piece (θ : ℝ) (m : ℕ) (k : ℤ) : Set ℝ := {x | k < scale θ m x ∧ scale θ m x < k + 1}

theorem isOpen_piece (θ : ℝ) (m : ℕ) (k : ℤ) : IsOpen (piece θ m k) := by
  change IsOpen ({x | (k : ℝ) < scale θ m x} ∩ {x | scale θ m x < k + 1})
  exact (isOpen_lt continuous_const (continuous_scale θ m)).inter
    (isOpen_lt (continuous_scale θ m) continuous_const)

theorem piece_eq {θ : ℝ} {m : ℕ} {k k' : ℤ} {x : ℝ} (h : x ∈ piece θ m k) (h' : x ∈ piece θ m k') :
    k = k' := by
  have h1 : (k : ℝ) < k' + 1 := h.1.trans h'.2
  have h2 : (k' : ℝ) < k + 1 := h'.1.trans h.2
  have h3 : k < k' + 1 := by exact_mod_cast h1
  have h4 : k' < k + 1 := by exact_mod_cast h2
  omega

theorem isOpen_cutU (θ : ℝ) (m : ℕ) : IsOpen (cutU θ m) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨k, hk, h⟩
  filter_upwards [(isOpen_piece θ m k).mem_nhds h] with y hy
  exact ⟨k, hk, hy⟩

theorem closure_cutU {θ : ℝ} {m : ℕ} {x : ℝ} (h : x ∈ closure (cutU θ m)) :
    x ∈ cutU θ m ∨ x ∈ cutS θ m := by
  rw [mem_closure_iff_nhds] at h
  by_cases hx : ∃ k : ℤ, scale θ m x = k
  · obtain ⟨k, hk⟩ := hx
    right
    refine ⟨k, ?_, hk⟩
    have h1 : {y | (k : ℝ) - 1 < scale θ m y} ∩ {y | scale θ m y < k + 1} ∈ 𝓝 x := by
      refine ((isOpen_lt continuous_const (continuous_scale θ m)).inter
        (isOpen_lt (continuous_scale θ m) continuous_const)).mem_nhds ⟨?_, ?_⟩
      · change (k : ℝ) - 1 < scale θ m x
        rw [hk]; linarith
      · change scale θ m x < k + 1
        rw [hk]; linarith
    obtain ⟨y, hy, k', hk', h2, h3⟩ := h _ h1
    have h4 : (k : ℝ) - 1 < k' + 1 := hy.1.trans h3
    have h5 : (k' : ℝ) < k + 1 := h2.trans hy.2
    have h6 : k - 1 < k' + 1 := by exact_mod_cast h4
    have h7 : k' < k + 1 := by exact_mod_cast h5
    omega
  · left
    push Not at hx
    have h1 : x ∈ piece θ m ⌊scale θ m x⌋ :=
      ⟨lt_of_le_of_ne (Int.floor_le _) (hx _).symm, Int.lt_floor_add_one _⟩
    obtain ⟨y, hy, k', hk', h2⟩ := h _ ((isOpen_piece θ m _).mem_nhds h1)
    obtain rfl := piece_eq hy h2
    exact ⟨_, hk', h1⟩

/-- The two systems of cuts that are used: `θ = 0` and `θ = 5 / 2`. -/
def IsShift (θ : ℝ) : Prop := ∀ n : ℕ, ∃ q : ℤ, θ * 5 ^ n - θ = 5 * q

theorem isShift_zero : IsShift 0 := fun n => ⟨0, by simp⟩

theorem isShift_half : IsShift (5 / 2) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨5 * q + 2, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

/-- After a cut the later scales are divisible by five. -/
theorem scale_of_cutS {θ : ℝ} (hθ : IsShift θ) {i j : ℕ} {x : ℝ} (h : x ∈ cutS θ i) (hij : i < j) :
    ∃ q : ℤ, scale θ j x = 5 * q := by
  obtain ⟨k, -, hk⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨q, hq⟩ := hθ (n + 1)
  refine ⟨5 ^ n * k + q, ?_⟩
  unfold scale at hk ⊢
  have h1 : (5 : ℝ) ^ (i + n + 1 + 1) * x = 5 ^ (n + 1) * (5 ^ (i + 1) * x) := by ring
  have h2 : (5 : ℝ) ^ (i + 1) * x = k + θ := by linarith
  rw [h1, h2]
  push_cast
  have h3 : (5 : ℝ) ^ (n + 1) = 5 * 5 ^ n := by ring
  have h4 : (5 : ℝ) ^ (n + 1) * (k + θ) - θ = 5 * 5 ^ n * k + (θ * 5 ^ (n + 1) - θ) := by
    rw [h3]; ring
  rw [h4, hq]
  ring

theorem cutS_unique {θ : ℝ} (hθ : IsShift θ) {i j : ℕ} {x : ℝ} (hi : x ∈ cutS θ i)
    (hj : x ∈ cutS θ j) : i = j := by
  have key : ∀ i j : ℕ, x ∈ cutS θ i → x ∈ cutS θ j → ¬ i < j := by
    intro i j hi hj hij
    obtain ⟨q, hq⟩ := scale_of_cutS hθ hi hij
    obtain ⟨k, hk, h1⟩ := hj
    rw [hq] at h1
    have h2 : 5 * q = k := by exact_mod_cast h1
    exact hk ⟨q, h2.symm⟩
  have h1 := key i j hi hj
  have h2 := key j i hj hi
  omega

theorem not_mem_cutU {θ : ℝ} (hθ : IsShift θ) {i j : ℕ} {x : ℝ} (hi : x ∈ cutS θ i) (hij : i ≤ j) :
    x ∉ cutU θ j := by
  have h1 : ∃ k : ℤ, scale θ j x = k := by
    rcases hij.eq_or_lt with rfl | hij
    · obtain ⟨k, -, hk⟩ := hi
      exact ⟨k, hk⟩
    · obtain ⟨q, hq⟩ := scale_of_cutS hθ hi hij
      exact ⟨5 * q, by push_cast; exact hq⟩
  obtain ⟨k, hk⟩ := h1
  rintro ⟨k', -, h2, h3⟩
  rw [hk] at h2 h3
  have h4 : k' < k := by exact_mod_cast h2
  have h5 : k < k' + 1 := by exact_mod_cast h3
  omega

/-- Every point lies in one of the two open sets of stage `m` or of stage `m + 1`. -/
theorem exists_cut (x : ℝ) (m : ℕ) :
    ∃ n, m ≤ n ∧ (x ∈ cutU 0 n ∨ x ∈ cutU (5 / 2) n) := by
  by_cases h : ∃ n : ℤ, 2 * scale 0 m x = n
  · obtain ⟨n, hn⟩ := h
    refine ⟨m + 1, Nat.le_succ m, ?_⟩
    have h1 : scale 0 (m + 1) x = 5 * scale 0 m x := by unfold scale; ring
    have h2 : scale (5 / 2) (m + 1) x = 5 * scale 0 m x - 5 / 2 := by unfold scale; ring
    rcases Int.even_or_odd' n with ⟨q, rfl | rfl⟩ <;> push_cast at hn
    · right
      refine ⟨5 * q - 3, by omega, ?_, ?_⟩ <;> rw [h2] <;> push_cast <;> linarith
    · left
      refine ⟨5 * q + 2, by omega, ?_, ?_⟩ <;> rw [h1] <;> push_cast <;> linarith
  · push Not at h
    refine ⟨m, le_rfl, ?_⟩
    have h1 := Int.floor_le (scale 0 m x)
    have h2 := Int.lt_floor_add_one (scale 0 m x)
    set k := ⌊scale 0 m x⌋ with hk
    have h3 : (k : ℝ) < scale 0 m x := lt_of_le_of_ne h1 fun h3 => h (2 * k) (by
      rw [← h3]; push_cast; ring)
    have h4 : scale (5 / 2) m x = scale 0 m x - 5 / 2 := by unfold scale; ring
    by_cases h5 : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3
    · exact Or.inl ⟨k, h5, h3, h2⟩
    · right
      have h6 : scale 0 m x ≠ k + 1 / 2 := fun h6 => h (2 * k + 1) (by
        rw [h6]; push_cast; ring)
      rcases lt_or_gt_of_ne h6 with h7 | h7
      · refine ⟨k - 3, by omega, ?_, ?_⟩ <;> rw [h4] <;> push_cast <;> linarith
      · refine ⟨k - 2, by omega, ?_, ?_⟩ <;> rw [h4] <;> push_cast <;> linarith

theorem dist_piece {θ : ℝ} {m : ℕ} {k : ℤ} {x y : ℝ} (hx : x ∈ piece θ m k) (hy : y ∈ piece θ m k) :
    |x - y| < 1 / 5 ^ (m + 1) := by
  have h0 : (0 : ℝ) < 5 ^ (m + 1) := by positivity
  rw [lt_div_iff₀ h0]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  unfold scale at h1 h2 h3 h4
  have h5 : |x - y| * 5 ^ (m + 1) = |5 ^ (m + 1) * x - 5 ^ (m + 1) * y| := by
    rw [← mul_sub, abs_mul, abs_of_pos h0, mul_comm]
  rw [h5, abs_lt]
  constructor <;> linarith

/-- The first lift along the cuts of a continuous function `t`. -/
theorem exists_cut_lift {X : Type} [TopologicalSpace X] [MetrizableSpace X] {g : X → X}
    (hg : IsRotation g) {t : X → ℝ} (ht : Continuous t) (htg : ∀ x, t (g x) = t x) {θ : ℝ}
    (hθ : IsShift θ) (hns : ¬ Splits g) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MetrizableSpace Y) (g' : Y → Y) (π : Y → X),
      IsRotation g' ∧ ¬ Splits g' ∧ Continuous π ∧ (∀ y, π (g' y) = g (π y)) ∧ ClopenOver π ∧
      ∀ i y, t (π y) ∈ cutU θ i →
        ∃ W : Set Y, IsClopen W ∧ y ∈ W ∧ ∀ z ∈ W, t (π z) ∈ cutU θ i := by
  have hpos : ∀ i x, 0 < Metric.infDist x (cutU θ i)ᶜ ↔ x ∈ cutU θ i := by
    intro i x
    have h1 : ((cutU θ i)ᶜ).Nonempty := by
      refine ⟨θ / 5 ^ (i + 1), ?_⟩
      rintro ⟨k, hk, h2, h3⟩
      have h4 : scale θ i (θ / 5 ^ (i + 1)) = 0 := by unfold scale; field_simp; ring
      rw [h4] at h2 h3
      have h5 : k < 0 := by exact_mod_cast h2
      have h6 : 0 < k + 1 := by exact_mod_cast h3
      omega
    rw [← (isOpen_cutU θ i).isClosed_compl.notMem_iff_infDist_pos h1, Set.notMem_compl_iff]
  have h := exists_lift hg (fun i x => Metric.infDist (t x) (cutU θ i)ᶜ) (fun i => t ⁻¹' cutS θ i)
    (fun i => (Metric.continuous_infDist_pt _).comp ht) (fun i x => Metric.infDist_nonneg)
    (fun i x => by rw [htg]) (fun i x => by rw [Set.mem_preimage, htg]; rfl)
    (fun i x hx => by
      simp only [hpos] at hx ⊢
      exact closure_cutU (ht.closure_preimage_subset _ hx))
    (fun i j x hi hj => cutS_unique hθ hi hj)
    (fun i j x hi hij => by
      refine le_antisymm (not_lt.1 fun h => ?_) Metric.infDist_nonneg
      exact not_mem_cutU hθ hi hij ((hpos j _).1 h)) hns
  simpa only [hpos] using h

/-! ### The arc space -/

/-- The points of the space. A vertex `(x, j)` is the point with `l = r = x`, `c = j`, `t = 0`. The
points with `l < r` form the arcs: `c` is the colour of the arc at `l`, and `t ∈ [0, 1]` is the
position on the arc. At the end `r` the arc has the colour `c + 1`. -/
@[ext]
structure Pt where
  l : ℝ
  r : ℝ
  c : ZMod 3
  t : ℝ
  le : l ≤ r
  t0 : 0 ≤ t
  t1 : t ≤ 1
  vert : l = r → t = 0

namespace Pt

/-- The two vertices at the ends of an arc. -/
def E : Bool → Pt → ℝ × ZMod 3
  | false, p => (p.l, p.c)
  | true, p => (p.r, p.c + 1)

/-- The distances to the two ends: there is a gap of length `r - l` at both ends. -/
def δ : Bool → Pt → ℝ
  | false, p => p.t + (p.r - p.l)
  | true, p => 1 - p.t + (p.r - p.l)

/-- Two points on the same arc, or the same vertex twice. -/
def Same (p q : Pt) : Prop := p.l = q.l ∧ p.r = q.r ∧ p.c = q.c

open Classical in
/-- The distance through the end `a` of `p` and the end `b` of `q`. -/
noncomputable def via (p q : Pt) (a b : Bool) : ℝ :=
  if E a p = E b q then min 1 (δ a p + δ b q) else 1

open Classical in
/-- The metric. -/
noncomputable def d (p q : Pt) : ℝ :=
  if Same p q then |p.t - q.t| else
    min (min (via p q false false) (via p q false true))
      (min (via p q true false) (via p q true true))

theorem δ_nonneg (a : Bool) (p : Pt) : 0 ≤ δ a p := by
  have h1 := p.le; have h2 := p.t0; have h3 := p.t1
  cases a <;> simp only [δ] <;> linarith

theorem one_le_add (p : Pt) {a b : Bool} (h : a ≠ b) : 1 ≤ δ a p + δ b p := by
  have h1 := p.le
  cases a <;> cases b <;> simp only [δ] <;> first | exact absurd rfl h | linarith

theorem zmod_ne (a : ZMod 3) : a + 1 ≠ a := by revert a; decide

theorem d_le_one (p q : Pt) : d p q ≤ 1 := by
  have h1 := p.t0; have h2 := p.t1; have h3 := q.t0; have h4 := q.t1
  unfold d
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    unfold via
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

theorem d_same {p q : Pt} (h : Same p q) : d p q = |p.t - q.t| := ite_eq_left h

theorem d_le {p q : Pt} {a b : Bool} (h : E a p = E b q) : d p q ≤ δ a p + δ b q := by
  have h1 := p.t0; have h2 := p.t1; have h3 := q.t0; have h4 := q.t1
  have h5 := p.le; have h6 := q.le
  by_cases hs : Same p q
  · rw [d_same hs]
    obtain ⟨-, -, hc⟩ := hs
    rw [abs_le]
    cases a <;> cases b <;> simp only [E, Prod.mk.injEq] at h <;> simp only [δ]
    · constructor <;> linarith
    · exact absurd (h.2.symm.trans hc) (zmod_ne _)
    · exact absurd (h.2.trans hc.symm) (zmod_ne _)
    · constructor <;> linarith
  · have h7 : via p q a b ≤ δ a p + δ b q := by
      unfold via
      rw [ite_eq_left h]
      exact min_le_right _ _
    refine le_trans ?_ h7
    unfold d
    rw [ite_eq_right hs]
    cases a <;> cases b
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

theorem d_cases (p q : Pt) : d p q = 1 ∨ (Same p q ∧ d p q = |p.t - q.t|) ∨
    ∃ a b, E a p = E b q ∧ d p q = δ a p + δ b q := by
  by_cases hs : Same p q
  · exact Or.inr (Or.inl ⟨hs, d_same hs⟩)
  · have h1 : ∃ a b, d p q = via p q a b := by
      unfold d
      rw [ite_eq_right hs]
      rcases min_choice (min (via p q false false) (via p q false true))
        (min (via p q true false) (via p q true true)) with h | h <;> rw [h]
      · rcases min_choice (via p q false false) (via p q false true) with h | h <;> rw [h]
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      · rcases min_choice (via p q true false) (via p q true true) with h | h <;> rw [h]
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
    obtain ⟨a, b, h⟩ := h1
    unfold via at h
    split_ifs at h with h2
    · rcases min_choice 1 (δ a p + δ b q) with h3 | h3 <;> rw [h3] at h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨a, b, h2, h⟩)
    · exact Or.inl h

theorem d_nonneg (p q : Pt) : 0 ≤ d p q := by
  rcases d_cases p q with h | ⟨-, h⟩ | ⟨a, b, -, h⟩ <;> rw [h]
  · exact zero_le_one
  · exact abs_nonneg _
  · exact add_nonneg (δ_nonneg _ _) (δ_nonneg _ _)

theorem Same.symm {p q : Pt} (h : Same p q) : Same q p := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Same.E {p q : Pt} (h : Same p q) (a : Bool) : E a p = E a q := by
  cases a <;> simp [Pt.E, h.1, h.2.1, h.2.2]

theorem Same.δ_le {p q : Pt} (h : Same p q) (a : Bool) : δ a p ≤ δ a q + |p.t - q.t| := by
  have h1 := abs_le.1 (le_refl |p.t - q.t|)
  cases a <;> simp only [Pt.δ, h.1, h.2.1] <;> linarith

theorem d_symm_le (p q : Pt) : d p q ≤ d q p := by
  rcases d_cases q p with h | ⟨hs, h⟩ | ⟨a, b, he, h⟩ <;> rw [h]
  · exact d_le_one _ _
  · rw [d_same hs.symm, abs_sub_comm]
  · rw [add_comm]; exact d_le he.symm

theorem d_triangle (p q s : Pt) : d p s ≤ d p q + d q s := by
  have h0 := d_le_one p s
  rcases d_cases p q with h | ⟨hs, h⟩ | ⟨a, b, he, h⟩
  · have := d_nonneg q s; linarith
  · rcases d_cases q s with h' | ⟨hs', h'⟩ | ⟨a', b', he', h'⟩
    · have := d_nonneg p q; linarith
    · rw [h, h', d_same ⟨hs.1.trans hs'.1, hs.2.1.trans hs'.2.1, hs.2.2.trans hs'.2.2⟩]
      exact abs_sub_le _ _ _
    · have h1 := d_le ((hs.E a').trans he')
      have h2 := hs.δ_le a'
      linarith
  · rcases d_cases q s with h' | ⟨hs', h'⟩ | ⟨a', b', he', h'⟩
    · have := d_nonneg p q; linarith
    · have h1 := d_le (he.trans (hs'.E b))
      have h2 := hs'.symm.δ_le b
      rw [abs_sub_comm] at h2
      linarith
    · by_cases hb : b = a'
      · subst hb
        have h1 := d_le (he.trans he')
        have h2 := δ_nonneg b q
        linarith
      · have h1 := one_le_add q hb
        have h2 := δ_nonneg a p
        have h3 := δ_nonneg b' s
        linarith

theorem eq_of_δ {p : Pt} {a : Bool} (h : δ a p ≤ 0) : a = false ∧ p.l = p.r := by
  have h1 := p.le; have h2 := p.t0; have h3 := p.t1
  cases a <;> simp only [δ] at h
  · exact ⟨rfl, by linarith⟩
  · have h4 : p.l = p.r := by linarith
    have := p.vert h4
    linarith

theorem eq_of_d {p q : Pt} (h : d p q = 0) : p = q := by
  rcases d_cases p q with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩ <;> rw [h] at h'
  · exact absurd h' zero_ne_one
  · exact Pt.ext hs.1 hs.2.1 hs.2.2 (sub_eq_zero.1 (abs_eq_zero.1 h'.symm))
  · have h1 := δ_nonneg a p
    have h2 := δ_nonneg b q
    obtain ⟨rfl, h3⟩ := eq_of_δ (p := p) (a := a) (by linarith)
    obtain ⟨rfl, h4⟩ := eq_of_δ (p := q) (a := b) (by linarith)
    simp only [E, Prod.mk.injEq] at he
    exact Pt.ext he.1 (by rw [← h3, ← h4, he.1]) he.2 (by rw [p.vert h3, q.vert h4])

noncomputable instance : MetricSpace Pt where
  dist := d
  dist_self p := by rw [d_same ⟨rfl, rfl, rfl⟩]; simp
  dist_comm p q := le_antisymm (d_symm_le p q) (d_symm_le q p)
  dist_triangle := d_triangle
  eq_of_dist_eq_zero := eq_of_d

theorem dist_def (p q : Pt) : dist p q = d p q := rfl

/-! ### The relation on the arc space -/

/-- `x` is an end of the interval of `p`. -/
def Touch (p : Pt) (x : ℝ) : Prop := x = p.l ∨ x = p.r

open Classical in
/-- The colour of `p` at its end `x`. -/
noncomputable def lab (p : Pt) (x : ℝ) : ZMod 3 := if x = p.l then p.c else p.c + 1

/-- Points close to a vertex. -/
theorem of_dist_vertex {p q : Pt} (hp : p.l = p.r) {ε : ℝ} (hε : ε ≤ 1) (h : dist q p < ε) :
    q.Touch p.l ∧ q.lab p.l = p.c ∧ q.r - q.l < ε := by
  have h0 : 0 < ε := dist_nonneg.trans_lt h
  rw [dist_def] at h
  rcases d_cases q p with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩ <;> rw [h'] at h
  · exact absurd h (not_lt.2 hε)
  · refine ⟨Or.inl hs.1.symm, by rw [lab, ite_eq_left hs.1.symm, hs.2.2], ?_⟩
    rw [hs.1, hs.2.1, hp, sub_self]
    exact h0
  · have h1 := δ_nonneg a q
    have h2 := q.le; have h3 := q.t0; have h4 := q.t1
    cases b
    · have h5 : δ false p = 0 := by simp [δ, p.vert hp, hp]
      rw [h5, add_zero] at h
      cases a <;> simp only [E, Prod.mk.injEq] at he <;> simp only [δ] at h
      · exact ⟨Or.inl he.1.symm, by rw [lab, ite_eq_left he.1.symm, he.2], by linarith⟩
      · have h6 : q.l ≠ q.r := by
          intro h6
          have := q.vert h6
          linarith
        refine ⟨Or.inr he.1.symm, ?_, by linarith⟩
        rw [lab, ite_eq_right (by rw [← he.1]; exact h6.symm), he.2]
    · exfalso
      have h5 : δ true p = 1 := by simp [δ, p.vert hp, hp]
      linarith

/-- Points close to a point of an arc. -/
theorem of_dist_arc {p q : Pt} {ε : ℝ} (hε : ε ≤ 1) (hp : ε ≤ p.r - p.l) (h : dist q p < ε) :
    Same q p ∧ |q.t - p.t| < ε := by
  rw [dist_def] at h
  rcases d_cases q p with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩ <;> rw [h'] at h
  · exact absurd h (not_lt.2 hε)
  · exact ⟨hs, h⟩
  · exfalso
    have h1 := δ_nonneg a q
    have h2 := p.t0; have h3 := p.t1
    have h4 : p.r - p.l ≤ δ b p := by cases b <;> simp only [δ] <;> linarith
    linarith

/-- At a common end the colour of `q` follows the colour of `p`. -/
def Beats (p q : Pt) : Prop := ∃ x, p.Touch x ∧ q.Touch x ∧ q.lab x = p.lab x + 1

/-- The difference of the colours does not depend on the common end. -/
theorem lab_diff {p q : Pt} {x y : ℝ} (hx : p.Touch x) (hx' : q.Touch x) (hy : p.Touch y)
    (hy' : q.Touch y) : q.lab x - p.lab x = q.lab y - p.lab y := by
  have h1 := p.le; have h2 := q.le
  by_cases hxy : x = y
  · rw [hxy]
  · have h3 : ∀ s : Pt, s.Touch x → s.Touch y → x < y → s.lab x = s.c ∧ s.lab y = s.c + 1 := by
      intro s hx hy hlt
      have h4 := s.le
      have h5 : x = s.l := by
        rcases hx with h | h
        · exact h
        · rcases hy with h' | h' <;> linarith
      exact ⟨by rw [lab, ite_eq_left h5],
        by rw [lab, ite_eq_right (by rw [← h5]; exact Ne.symm hxy)]⟩
    have h3' : ∀ s : Pt, s.Touch x → s.Touch y → y < x → s.lab x = s.c + 1 ∧ s.lab y = s.c := by
      intro s hx hy hlt
      have h4 := s.le
      have h5 : y = s.l := by
        rcases hy with h | h
        · exact h
        · rcases hx with h' | h' <;> linarith
      exact ⟨by rw [lab, ite_eq_right (by rw [← h5]; exact hxy)], by rw [lab, ite_eq_left h5]⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [(h3 p hx hy h).1, (h3 p hx hy h).2, (h3 q hx' hy' h).1, (h3 q hx' hy' h).2]; ring
    · rw [(h3' p hx hy h).1, (h3' p hx hy h).2, (h3' q hx' hy' h).1, (h3' q hx' hy' h).2]; ring

theorem zmod_two : (1 : ZMod 3) ≠ -1 := by decide

theorem zmod_cases (a b : ZMod 3) (h : a ≠ b) : b = a + 1 ∨ a = b + 1 := by
  revert a b; decide

theorem Beats.asymm {p q : Pt} (h : Beats p q) : ¬ Beats q p := by
  rintro ⟨y, hy, hy', h2⟩
  obtain ⟨x, hx, hx', h1⟩ := h
  have h3 := lab_diff hx hx' hy' hy
  rw [h1, h2] at h3
  exact zmod_two (by linear_combination h3)

theorem Touch.le {p : Pt} {x : ℝ} (h : p.Touch x) : p.l ≤ x ∧ x ≤ p.r := by
  have := p.le
  rcases h with rfl | rfl
  · exact ⟨le_rfl, this⟩
  · exact ⟨this, le_rfl⟩

/-! ### The rotation of the arc space -/

/-- The rotation of the colours. -/
def rot (p : Pt) : Pt := { p with c := p.c + 1 }

theorem rot_rot_rot (p : Pt) : p.rot.rot.rot = p := by
  refine Pt.ext rfl rfl ?_ rfl
  change p.c + 1 + 1 + 1 = p.c
  have : ∀ a : ZMod 3, a + 1 + 1 + 1 = a := by decide
  exact this _

theorem rot_ne (p : Pt) : p.rot ≠ p := fun h => zmod_ne p.c (congrArg Pt.c h)

theorem dist_rot_le (p q : Pt) : dist p.rot q.rot ≤ dist p q := by
  rw [dist_def, dist_def]
  rcases d_cases p q with h | ⟨hs, h⟩ | ⟨a, b, he, h⟩ <;> rw [h]
  · exact d_le_one _ _
  · exact (d_same (p := p.rot) (q := q.rot) ⟨hs.1, hs.2.1, by simp [rot, hs.2.2]⟩).le
  · have h1 : ∀ (a : Bool) (s : Pt), E a s.rot = ((E a s).1, (E a s).2 + 1) := by
      intro a s; cases a <;> rfl
    have h2 : ∀ (a : Bool) (s : Pt), δ a s.rot = δ a s := by intro a s; cases a <;> rfl
    have h3 := d_le (p := p.rot) (q := q.rot) (a := a) (b := b) (by rw [h1, h1, he])
    rwa [h2, h2] at h3

theorem continuous_rot : Continuous rot :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by simpa using dist_rot_le p q).continuous

/-- The arc with the ends `x` and `y` and the colour `c`. -/
def arc {x y : ℝ} (h : x < y) (c : ZMod 3) (t : Set.Icc (0 : ℝ) 1) : Pt :=
  ⟨x, y, c, t, h.le, t.2.1, t.2.2, fun h' => absurd h' h.ne⟩

theorem continuous_arc {x y : ℝ} (h : x < y) (c : ZMod 3) : Continuous (arc h c) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [dist_def, d_same (p := arc h c s) (q := arc h c t) ⟨rfl, rfl, rfl⟩]
    simp [arc, Subtype.dist_eq, Real.dist_eq]).continuous

/-- The vertex `(x, c)`. -/
def vtx (x : ℝ) (c : ZMod 3) : Pt := ⟨x, x, c, 0, le_rfl, le_rfl, zero_le_one, fun _ => rfl⟩

/-- Every open set `A` that contains exactly one point of every orbit leads to a contradiction. -/
theorem no_section {A : Set Pt} (hA : IsOpen A)
    (h1 : ∀ p : Pt, p ∈ A ∨ p.rot ∈ A ∨ p.rot.rot ∈ A)
    (h2 : ∀ p : Pt, p ∈ A → p.rot ∉ A) : False := by
  have hcl : IsClopen A := by
    refine ⟨⟨?_⟩, hA⟩
    have : Aᶜ = rot ⁻¹' A ∪ (rot ∘ rot) ⁻¹' A := by
      ext p
      constructor
      · intro hp
        exact (h1 p).resolve_left hp
      · rintro (hp | hp) hp'
        · exact h2 p hp' hp
        · have h3 := h2 _ hp
          exact h3 (by change p.rot.rot.rot ∈ A; rwa [rot_rot_rot])
    rw [this]
    exact (hA.preimage continuous_rot).union (hA.preimage (continuous_rot.comp continuous_rot))
  have h3 : ∀ x : ℝ, ∃ c : ZMod 3, ∃ N : ℕ, Metric.ball (vtx x c) (1 / (N + 1)) ⊆ A := by
    intro x
    have h4 : ∃ c, vtx x c ∈ A := by
      rcases h1 (vtx x 0) with h | h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨c, hc⟩ := h4
    obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 hA _ hc
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨c, N, (Metric.ball_subset_ball hN.le).trans h5⟩
  choose s N h3 using h3
  obtain ⟨x, y, ⟨hs, hN, hfl⟩, hxy⟩ : ∃ x y : ℝ, (s x = s y ∧ N x = N y ∧
      ⌊x * (N x + 1)⌋ = ⌊y * (N y + 1)⌋) ∧ x < y := by
    have h2 := not_injective_uncountable_countable
      fun x : ℝ => (s x, N x, ⌊x * ((N x : ℝ) + 1)⌋)
    unfold Function.Injective at h2
    push Not at h2
    obtain ⟨x, y, h3, h4⟩ := h2
    simp only [Prod.mk.injEq] at h3
    rcases lt_or_gt_of_ne h4 with h | h
    · exact ⟨x, y, h3, h⟩
    · exact ⟨y, x, ⟨h3.1.symm, h3.2.1.symm, h3.2.2.symm⟩, h⟩
  have hclose : y - x < 1 / ((N x : ℝ) + 1) := by
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have h3 : (0 : ℝ) < N x + 1 := by positivity
    rw [← hN, ← sub_mul, abs_mul, abs_of_pos h3, abs_sub_comm, abs_of_pos (sub_pos.2 hxy)] at h2
    rwa [lt_div_iff₀ h3]
  -- the arc that starts near `(x, s x)`
  have h4 : arc hxy (s x) ⟨0, le_rfl, zero_le_one⟩ ∈ A := by
    refine h3 x ?_
    rw [Metric.mem_ball, dist_def]
    refine (d_le (a := false) (b := false) (by simp [E, arc, vtx])).trans_lt ?_
    simpa [δ, arc, vtx] using hclose
  have h5 : arc hxy (s x) ⟨1, zero_le_one, le_rfl⟩ ∈ A := by
    have h6 : IsClopen (arc hxy (s x) ⁻¹' A) := hcl.preimage (continuous_arc hxy (s x))
    rcases isClopen_iff.1 h6 with h7 | h7
    · exact absurd h4 (by simpa using Set.eq_empty_iff_forall_notMem.1 h7 ⟨0, le_rfl, zero_le_one⟩)
    · exact Set.eq_univ_iff_forall.1 h7 ⟨1, zero_le_one, le_rfl⟩
  -- the arc that ends near `(y, s y)`
  have h6 : arc hxy (s y - 1) ⟨1, zero_le_one, le_rfl⟩ ∈ A := by
    refine h3 y ?_
    rw [Metric.mem_ball, dist_def]
    refine (d_le (a := true) (b := false) (by simp [E, arc, vtx])).trans_lt ?_
    rw [← hN]
    simpa [δ, arc, vtx] using hclose
  refine h2 _ h6 ?_
  have h7 : (arc hxy (s y - 1) ⟨1, zero_le_one, le_rfl⟩).rot =
      arc hxy (s x) ⟨1, zero_le_one, le_rfl⟩ := by
    simp [arc, rot, hs]
  rwa [h7]

/-! ### The height -/

theorem isRotation_rot : IsRotation rot := ⟨continuous_rot, rot_rot_rot, rot_ne⟩

theorem not_splits_rot : ¬ Splits rot := fun ⟨_, hA, h1, h2⟩ => no_section hA h1 h2

/-- The distance to the set of vertices. -/
noncomputable def ht (p : Pt) : ℝ := min p.t (1 - p.t) + (p.r - p.l)

theorem ht_nonneg (p : Pt) : 0 ≤ ht p := by
  have h1 := p.le; have h2 := p.t0; have h3 := p.t1
  exact add_nonneg (le_min h2 (by linarith)) (by linarith)

theorem ht_le (a : Bool) (p : Pt) : ht p ≤ δ a p := by
  unfold ht
  cases a <;> simp only [δ]
  · linarith [min_le_left p.t (1 - p.t)]
  · linarith [min_le_right p.t (1 - p.t)]

theorem ht_sub_le {p q : Pt} (h : dist p q < 1) : |ht p - ht q| ≤ dist p q := by
  rw [dist_def] at h ⊢
  rcases d_cases p q with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩
  · exact absurd h' h.ne
  · rw [h']
    have h1 : ht p - ht q = min p.t (1 - p.t) - min q.t (1 - q.t) := by
      unfold ht
      rw [hs.1, hs.2.1]
      ring
    have h2 : |(1 - p.t) - (1 - q.t)| = |p.t - q.t| := by
      rw [abs_sub_comm p.t q.t]; congr 1; ring
    rw [h1]
    have h3 := abs_min_sub_min_le_max p.t (1 - p.t) q.t (1 - q.t)
    rwa [h2, max_self] at h3
  · rw [h', abs_le]
    have h1 := ht_nonneg p; have h2 := ht_nonneg q
    have h3 := ht_le a p; have h4 := ht_le b q
    constructor <;> linarith

theorem continuous_ht : Continuous ht := by
  rw [Metric.continuous_iff]
  intro q ε hε
  refine ⟨min ε 1, lt_min hε one_pos, fun p hp => ?_⟩
  exact (ht_sub_le (hp.trans_le (min_le_right _ _))).trans_lt (hp.trans_le (min_le_left _ _))

theorem exists_end (p : Pt) : ∃ a, ht p = δ a p := by
  unfold ht
  rcases min_choice p.t (1 - p.t) with h | h <;> rw [h]
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem dist_vtx_le (p : Pt) (a : Bool) : dist p (vtx (E a p).1 (E a p).2) ≤ δ a p := by
  have h := d_le (p := p) (q := vtx (E a p).1 (E a p).2) (a := a) (b := false) rfl
  simpa [δ, vtx, dist_def] using h

/-- Different vertices have distance one. -/
theorem dist_vertices {v w : Pt} (hv : v.l = v.r) (hw : w.l = w.r) (h : v ≠ w) : 1 ≤ dist v w := by
  by_contra h1
  obtain ⟨h2, h3, -⟩ := of_dist_vertex hw le_rfl (not_le.1 h1)
  have h4 : w.l = v.l := by
    rcases h2 with h2 | h2
    · exact h2
    · rw [h2, hv]
  have h5 : v.c = w.c := by rw [← h3, h4, lab, ite_eq_left rfl]
  exact h (Pt.ext h4.symm (by rw [← hv, ← hw, h4]) h5 (by rw [v.vert hv, w.vert hw]))

/-- The points off an arc are not close to the points of the arc. -/
theorem le_dist_of_not_same {p a b : Pt} (ha : Same a p) (hb : ¬ Same b p) :
    min 1 (p.r - p.l) ≤ dist a b := by
  rw [dist_def]
  rcases d_cases a b with h | ⟨h, -⟩ | ⟨x, y, -, h⟩
  · rw [h]; exact min_le_left _ _
  · exact absurd ⟨h.1.symm.trans ha.1, h.2.1.symm.trans ha.2.1, h.2.2.symm.trans ha.2.2⟩ hb
  · rw [h]
    have h1 := δ_nonneg y b
    have h2 := a.t0; have h3 := a.t1
    have h4 : a.r - a.l ≤ δ x a := by cases x <;> simp only [δ] <;> linarith
    rw [ha.1, ha.2.1] at h4
    exact (min_le_right _ _).trans (by linarith)

open Classical in
/-- The parameter on the arc of `p`, and `2` elsewhere. -/
noncomputable def par (p q : Pt) : ℝ := if Same q p then q.t else 2

theorem continuous_par {p : Pt} (hp : p.l < p.r) : Continuous (par p) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨min ε (min 1 (p.r - p.l)), lt_min hε (lt_min one_pos (sub_pos.2 hp)), fun a ha => ?_⟩
  have h1 := ha.trans_le (min_le_right _ _)
  by_cases hs : Same a p <;> by_cases hs' : Same b p
  · have h2 : Same a b := ⟨hs.1.trans hs'.1.symm, hs.2.1.trans hs'.2.1.symm,
      hs.2.2.trans hs'.2.2.symm⟩
    rw [par, par, ite_eq_left hs, ite_eq_left hs', Real.dist_eq, ← d_same h2]
    exact ha.trans_le (min_le_left _ _)
  · exact absurd h1 (not_lt.2 (le_dist_of_not_same hs hs'))
  · rw [dist_comm] at h1
    exact absurd h1 (not_lt.2 (le_dist_of_not_same hs' hs))
  · rw [par, par, ite_eq_right hs, ite_eq_right hs', dist_self]
    exact hε

theorem same_of_par {p q : Pt} (h : par p q < 3 / 2) : Same q p ∧ par p q = q.t := by
  by_cases hs : Same q p
  · exact ⟨hs, ite_eq_left hs⟩
  · rw [par, ite_eq_right hs] at h
    norm_num at h

theorem par_ne (p q : Pt) : par p q ≠ 3 / 2 := by
  by_cases hs : Same q p
  · rw [par, ite_eq_left hs]
    have := q.t1
    intro h
    linarith
  · rw [par, ite_eq_right hs]
    norm_num

/-- The points with heights in a small open interval form a set in which every point has small
relatively clopen neighbourhoods. -/
theorem slab (p : Pt) {V : Set Pt} (hV : V ∈ 𝓝 p) : ∃ η > 0, ∀ a b, a < ht p → ht p < b →
    b - a < η → ∃ V' : Set Pt, IsOpen V' ∧ p ∈ V' ∧ V' ⊆ V ∧ (∀ q ∈ V', a < ht q ∧ ht q < b) ∧
      IsOpen ({q | a < ht q ∧ ht q < b} \ V') := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hslab : ∀ a b : ℝ, IsOpen {q : Pt | a < ht q ∧ ht q < b} := fun a b =>
    (isOpen_lt continuous_const continuous_ht).inter (isOpen_lt continuous_ht continuous_const)
  rcases p.le.eq_or_lt with hp | hp
  · -- a vertex
    have h0 : ht p = 0 := by simp [ht, p.vert hp, hp]
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun a b ha hb hab => ?_⟩
    rw [h0] at ha hb
    have hbε : b < ε := by linarith [min_le_left ε (1 / 2)]
    have hb2 : b < 1 / 2 := by linarith [min_le_right ε (1 / 2)]
    refine ⟨Metric.ball p b, Metric.isOpen_ball, Metric.mem_ball_self hb,
      (Metric.ball_subset_ball hbε.le).trans hεV, fun q hq => ?_, ?_⟩
    · have h1 : dist q p < b := hq
      have h2 := ht_sub_le (h1.trans (by linarith))
      rw [h0, sub_zero, abs_of_nonneg (ht_nonneg q)] at h2
      exact ⟨ha.trans_le (ht_nonneg q), h2.trans_lt h1⟩
    · rw [Metric.isOpen_iff]
      rintro q ⟨hq, hqb⟩
      obtain ⟨e, he⟩ := exists_end q
      have h1 := dist_vtx_le q e
      rw [← he] at h1
      set v := vtx (E e q).1 (E e q).2 with hv
      have hvp : v ≠ p := by
        rintro rfl
        exact hqb (h1.trans_lt hq.2)
      have h2 : 1 ≤ dist v p := dist_vertices rfl hp hvp
      obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 (hslab a b) q hq
      refine ⟨min ρ (b - ht q), lt_min hρ (sub_pos.2 hq.2), fun q' hq' => ⟨?_, fun hq'b => ?_⟩⟩
      · exact hρs (Metric.ball_subset_ball (min_le_left _ _) hq')
      · have h3 : dist q' q < b - ht q := lt_of_lt_of_le hq' (min_le_right _ _)
        have h4 : dist q' p < b := hq'b
        have h5 := dist_triangle4 v q q' p
        rw [dist_comm v q, dist_comm q q'] at h5
        linarith
  · -- a point of an arc
    have hpp : par p p = p.t := ite_eq_left ⟨rfl, rfl, rfl⟩
    have hc := continuous_par hp
    have hmem : ∀ q, Same q p → |q.t - p.t| < ε → q ∈ V := fun q hs h =>
      hεV (by rw [Metric.mem_ball, dist_def, d_same hs]; exact h)
    have hht : ∀ q, Same q p → ht q = min q.t (1 - q.t) + (p.r - p.l) := fun q hs => by
      unfold ht; rw [hs.1, hs.2.1]
    rcases lt_trichotomy p.t (1 / 2) with h | h | h
    · refine ⟨min ε (1 / 2 - p.t), lt_min hε (by linarith), fun a b ha hb hab => ?_⟩
      have h1 := hab.trans_le (min_le_left _ _)
      have h2 := hab.trans_le (min_le_right _ _)
      have h3 : ht p = p.t + (p.r - p.l) := by rw [ht, min_eq_left (by linarith)]
      refine ⟨{q | a < ht q ∧ ht q < b} ∩ {q | par p q < 1 / 2}, (hslab a b).inter
        (isOpen_lt hc continuous_const), ⟨⟨ha, hb⟩, by rw [Set.mem_ofPred_eq, hpp]; exact h⟩,
        fun q hq => ?_, fun q hq => hq.1, ?_⟩
      · obtain ⟨hs, h4⟩ := same_of_par (hq.2.trans (by norm_num : (1 : ℝ) / 2 < 3 / 2))
        have h5 : q.t < 1 / 2 := h4 ▸ hq.2
        have h6 := hht q hs
        rw [min_eq_left (by linarith)] at h6
        refine hmem q hs ?_
        rw [abs_lt]
        constructor <;> linarith [hq.1.1, hq.1.2]
      · have h4 : {q | a < ht q ∧ ht q < b} \ ({q | a < ht q ∧ ht q < b} ∩ {q | par p q < 1 / 2}) =
            {q | a < ht q ∧ ht q < b} ∩ {q | 1 / 2 < par p q} := by
          ext q
          constructor
          · rintro ⟨hq, hq'⟩
            refine ⟨hq, ?_⟩
            change 1 / 2 < par p q
            refine lt_of_le_of_ne (not_lt.1 fun h5 => hq' ⟨hq, h5⟩) fun h5 => ?_
            obtain ⟨hs, h6⟩ := same_of_par (p := p) (q := q) (by rw [← h5]; norm_num)
            have h7 : q.t = 1 / 2 := by rw [← h6, ← h5]
            have h8 := hht q hs
            rw [h7, min_eq_left (by norm_num)] at h8
            linarith [hq.2]
          · rintro ⟨hq, hq'⟩
            change 1 / 2 < par p q at hq'
            exact ⟨hq, fun h5 => lt_asymm (show par p q < 1 / 2 from h5.2) hq'⟩
        rw [h4]
        exact (hslab a b).inter (isOpen_lt continuous_const hc)
    · refine ⟨ε, hε, fun a b ha hb hab => ?_⟩
      have h3 : ht p = 1 / 2 + (p.r - p.l) := by rw [ht, h, min_eq_left (by norm_num)]
      refine ⟨{q | a < ht q ∧ ht q < b} ∩ {q | par p q < 3 / 2}, (hslab a b).inter
        (isOpen_lt hc continuous_const), ⟨⟨ha, hb⟩, by rw [Set.mem_ofPred_eq, hpp, h]; norm_num⟩,
        fun q hq => ?_, fun q hq => hq.1, ?_⟩
      · obtain ⟨hs, -⟩ := same_of_par hq.2
        have h6 := hht q hs
        have h7 := min_le_left q.t (1 - q.t)
        have h8 := min_le_right q.t (1 - q.t)
        refine hmem q hs ?_
        rw [h, abs_lt]
        constructor <;> linarith [hq.1.1, hq.1.2]
      · have h4 : {q | a < ht q ∧ ht q < b} \ ({q | a < ht q ∧ ht q < b} ∩ {q | par p q < 3 / 2}) =
            {q | a < ht q ∧ ht q < b} ∩ {q | 3 / 2 < par p q} := by
          ext q
          constructor
          · rintro ⟨hq, hq'⟩
            refine ⟨hq, ?_⟩
            change 3 / 2 < par p q
            exact lt_of_le_of_ne (not_lt.1 fun h5 => hq' ⟨hq, h5⟩) (par_ne p q).symm
          · rintro ⟨hq, hq'⟩
            change 3 / 2 < par p q at hq'
            exact ⟨hq, fun h5 => lt_asymm (show par p q < 3 / 2 from h5.2) hq'⟩
        rw [h4]
        exact (hslab a b).inter (isOpen_lt continuous_const hc)
    · refine ⟨min ε (p.t - 1 / 2), lt_min hε (by linarith), fun a b ha hb hab => ?_⟩
      have h1 := hab.trans_le (min_le_left _ _)
      have h2 := hab.trans_le (min_le_right _ _)
      have h3 : ht p = 1 - p.t + (p.r - p.l) := by rw [ht, min_eq_right (by linarith)]
      have ht1 := p.t1
      refine ⟨{q | a < ht q ∧ ht q < b} ∩ ({q | 1 / 2 < par p q} ∩ {q | par p q < 3 / 2}),
        (hslab a b).inter ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)),
        ⟨⟨ha, hb⟩, by rw [Set.mem_ofPred_eq, hpp]; exact h,
          by rw [Set.mem_ofPred_eq, hpp]; linarith⟩, fun q hq => ?_, fun q hq => hq.1, ?_⟩
      · obtain ⟨hs, h4⟩ := same_of_par hq.2.2
        have h5 : 1 / 2 < q.t := h4 ▸ hq.2.1
        have h6 := hht q hs
        rw [min_eq_right (by linarith)] at h6
        refine hmem q hs ?_
        rw [abs_lt]
        constructor <;> linarith [hq.1.1, hq.1.2]
      · have h4 : {q | a < ht q ∧ ht q < b} \
            ({q | a < ht q ∧ ht q < b} ∩ ({q | 1 / 2 < par p q} ∩ {q | par p q < 3 / 2})) =
            {q | a < ht q ∧ ht q < b} ∩ ({q | par p q < 1 / 2} ∪ {q | 3 / 2 < par p q}) := by
          ext q
          constructor
          · rintro ⟨hq, hq'⟩
            refine ⟨hq, ?_⟩
            by_cases h5 : par p q < 3 / 2
            · left
              change par p q < 1 / 2
              refine lt_of_le_of_ne (not_lt.1 fun h6 => hq' ⟨hq, h6, h5⟩) fun h6 => ?_
              obtain ⟨hs, h7⟩ := same_of_par h5
              have h8 : q.t = 1 / 2 := by rw [← h7, h6]
              have h9 := hht q hs
              rw [h8, min_eq_left (by norm_num)] at h9
              linarith [hq.2]
            · right
              change 3 / 2 < par p q
              exact lt_of_le_of_ne (not_lt.1 h5) (par_ne p q).symm
          · rintro ⟨hq, hq' | hq'⟩
            · change par p q < 1 / 2 at hq'
              exact ⟨hq, fun h5 => lt_asymm (show 1 / 2 < par p q from h5.2.1) hq'⟩
            · change 3 / 2 < par p q at hq'
              exact ⟨hq, fun h5 => lt_asymm (show par p q < 3 / 2 from h5.2.2) hq'⟩
        rw [h4]
        exact (hslab a b).inter
          ((isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc))

/-! ### The relation on the arc space is clopen -/

theorem beats_iff {p q : Pt} {x : ℝ} (hp : p.Touch x) (hq : q.Touch x) :
    Beats p q ↔ q.lab x = p.lab x + 1 := by
  refine ⟨fun ⟨y, hy, hy', h⟩ => ?_, fun h => ⟨x, hp, hq, h⟩⟩
  have h1 := lab_diff hp hq hy hy'
  rw [h] at h1
  linear_combination h1

theorem near_touch {p : Pt} {x : ℝ} (hx : p.Touch x) :
    ∃ ε > 0, ∀ p', dist p' p < ε → p'.Touch x ∧ p'.lab x = p.lab x := by
  rcases p.le.eq_or_lt with hp | hp
  · refine ⟨1, one_pos, fun p' h => ?_⟩
    obtain ⟨h1, h2, -⟩ := of_dist_vertex hp le_rfl h
    have h3 : x = p.l := by
      rcases hx with h | h
      · exact h
      · rw [h, hp]
    rw [h3]
    exact ⟨h1, by rw [h2, lab, ite_eq_left rfl]⟩
  · refine ⟨min 1 (p.r - p.l), lt_min one_pos (sub_pos.2 hp), fun p' h => ?_⟩
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := of_dist_arc (min_le_left _ _) (min_le_right _ _) h
    exact ⟨by unfold Touch; rw [h1, h2]; exact hx, by unfold lab; rw [h1, h3]⟩

theorem near_ends (p : Pt) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ p', dist p' p < ε → ∀ x, p'.Touch x → ∃ y, p.Touch y ∧ |x - y| < ρ := by
  rcases p.le.eq_or_lt with hp | hp
  · refine ⟨min 1 ρ, lt_min one_pos hρ, fun p' h x hx => ⟨p.l, Or.inl rfl, ?_⟩⟩
    obtain ⟨h1, -, h3⟩ := of_dist_vertex hp (min_le_left _ _) h
    have h4 := h3.trans_le (min_le_right _ _)
    rw [abs_lt]
    constructor <;> linarith [h1.le.1, h1.le.2, hx.le.1, hx.le.2]
  · refine ⟨min 1 (p.r - p.l), lt_min one_pos (sub_pos.2 hp), fun p' h x hx => ⟨x, ?_, ?_⟩⟩
    · obtain ⟨⟨h1, h2, -⟩, -⟩ := of_dist_arc (min_le_left _ _) (min_le_right _ _) h
      unfold Touch at hx ⊢
      rwa [h1, h2] at hx
    · rw [sub_self, abs_zero]
      exact hρ

theorem beats_stable (p q : Pt) : ∃ ε > 0, ∀ p' q', dist p' p < ε → dist q' q < ε →
    (Beats p' q' ↔ Beats p q) := by
  by_cases h : ∃ x, p.Touch x ∧ q.Touch x
  · obtain ⟨x, hx, hx'⟩ := h
    obtain ⟨ε, hε, h1⟩ := near_touch hx
    obtain ⟨ε', hε', h2⟩ := near_touch hx'
    refine ⟨min ε ε', lt_min hε hε', fun p' q' h3 h4 => ?_⟩
    obtain ⟨h5, h6⟩ := h1 p' (h3.trans_le (min_le_left _ _))
    obtain ⟨h7, h8⟩ := h2 q' (h4.trans_le (min_le_right _ _))
    rw [beats_iff h5 h7, beats_iff hx hx', h6, h8]
  · push Not at h
    have h0 : ∀ y z, p.Touch y → q.Touch z → 0 < |y - z| := fun y z hy hz =>
      abs_pos.2 (sub_ne_zero.2 fun h1 => h y hy (h1 ▸ hz))
    have hl : p.Touch p.l := Or.inl rfl
    have hr : p.Touch p.r := Or.inr rfl
    have hl' : q.Touch q.l := Or.inl rfl
    have hr' : q.Touch q.r := Or.inr rfl
    set ρ := min (min |p.l - q.l| |p.l - q.r|) (min |p.r - q.l| |p.r - q.r|) with hρdef
    have hρ : 0 < ρ := lt_min (lt_min (h0 _ _ hl hl') (h0 _ _ hl hr'))
      (lt_min (h0 _ _ hr hl') (h0 _ _ hr hr'))
    have h1 : ∀ y z, p.Touch y → q.Touch z → ρ ≤ |y - z| := by
      rintro y z (rfl | rfl) (rfl | rfl)
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨ε, hε, h2⟩ := near_ends p (half_pos hρ)
    obtain ⟨ε', hε', h3⟩ := near_ends q (half_pos hρ)
    refine ⟨min ε ε', lt_min hε hε', fun p' q' h4 h5 => iff_of_false ?_ ?_⟩
    · rintro ⟨x, hx, hx', -⟩
      obtain ⟨y, hy, h6⟩ := h2 p' (h4.trans_le (min_le_left _ _)) x hx
      obtain ⟨z, hz, h7⟩ := h3 q' (h5.trans_le (min_le_right _ _)) x hx'
      have h8 := h1 y z hy hz
      have h9 := abs_sub_le y x z
      rw [abs_sub_comm y x] at h9
      linarith
    · rintro ⟨x, hx, hx', -⟩
      exact h x hx hx'

theorem beats_rot (p : Pt) : Beats p p.rot := by
  refine ⟨p.l, Or.inl rfl, Or.inl rfl, ?_⟩
  simp [lab, rot]

end Pt

/-! ### Small clopen neighbourhoods -/

/-- A point under a cut has small clopen neighbourhoods. -/
theorem exists_clopen {Y : Type} [TopologicalSpace Y] {pr : Y → Pt} (hpr : Continuous pr) {θ : ℝ}
    {n : ℕ} {y : Y} (hcut : (pr y).ht ∈ cutU θ n)
    (hsheet : ∃ W, IsClopen W ∧ y ∈ W ∧ ∀ z ∈ W, (pr z).ht ∈ cutU θ n) {V : Set Pt} {η : ℝ}
    (hη : ∀ a b, a < (pr y).ht → (pr y).ht < b → b - a < η → ∃ V' : Set Pt, IsOpen V' ∧ pr y ∈ V' ∧
      V' ⊆ V ∧ (∀ q ∈ V', a < q.ht ∧ q.ht < b) ∧ IsOpen ({q | a < q.ht ∧ q.ht < b} \ V'))
    (hn : 1 / 5 ^ (n + 1) < η) : ∃ W : Set Y, IsClopen W ∧ y ∈ W ∧ W ⊆ pr ⁻¹' V := by
  obtain ⟨W, hW, hy, hWcut⟩ := hsheet
  obtain ⟨k, -, h1, h2⟩ := hcut
  have h0 : (0 : ℝ) < 5 ^ (n + 1) := by positivity
  have hpiece : ∀ x : ℝ, x ∈ piece θ n k ↔
      (k + θ) / 5 ^ (n + 1) < x ∧ x < (k + 1 + θ) / 5 ^ (n + 1) := by
    intro x
    rw [div_lt_iff₀ h0, lt_div_iff₀ h0]
    unfold piece scale
    constructor
    · rintro ⟨h3, h4⟩
      constructor <;> linarith
    · rintro ⟨h3, h4⟩
      constructor <;> linarith
  have h3 := (hpiece _).1 ⟨h1, h2⟩
  obtain ⟨V', hV', hyV', hVV', hV'p, hV'c⟩ := hη _ _ h3.1 h3.2 (by
    rw [← sub_div]
    convert hn using 2
    ring)
  refine ⟨W ∩ pr ⁻¹' V', ⟨?_, hW.2.inter (hV'.preimage hpr)⟩, ⟨hy, hyV'⟩, fun z hz => hVV' hz.2⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  by_cases hzW : z ∈ W
  · have hzV : pr z ∉ V' := fun h => hz ⟨hzW, h⟩
    obtain ⟨k', -, h4⟩ := hWcut z hzW
    by_cases hk : k' = k
    · subst hk
      have h5 := (hpiece _).1 h4
      filter_upwards [(hV'c.preimage hpr).mem_nhds ⟨h5, hzV⟩] with w hw h6
      exact hw.2 h6.2
    · have h5 : pr ⁻¹' (Pt.ht ⁻¹' piece θ n k') ∈ 𝓝 z :=
        (((isOpen_piece θ n k').preimage Pt.continuous_ht).preimage hpr).mem_nhds h4
      filter_upwards [h5] with w hw h6
      exact hk (piece_eq hw ((hpiece _).2 (hV'p _ h6.2)))
  · filter_upwards [hW.1.isOpen_compl.mem_nhds hzW] with w hw h
    exact hw h.1

/-! ### The result -/

/-- Two sequences are compared at the first place where they differ. -/
def Before {L : Type} [LinearOrder L] (a b : ℕ → L) : Prop := ∃ n, (∀ m < n, a m = b m) ∧ a n < b n

theorem Before.asymm {L : Type} [LinearOrder L] {a b : ℕ → L} (h : Before a b) : ¬ Before b a := by
  rintro ⟨m, h1, h2⟩
  obtain ⟨n, h3, h4⟩ := h
  rcases lt_trichotomy m n with h | h | h
  · exact h2.ne (h3 m h).symm
  · subst h
    exact lt_asymm h2 h4
  · exact h4.ne (h1 n h).symm

theorem before_or {L : Type} [LinearOrder L] {a b : ℕ → L} (h : a ≠ b) :
    Before a b ∨ Before b a := by
  classical
  have h1 : ∃ n, a n ≠ b n := Function.ne_iff.1 h
  have h2 : ∀ m < Nat.find h1, a m = b m := fun m hm => not_not.1 (Nat.find_min h1 hm)
  rcases lt_or_gt_of_ne (Nat.find_spec h1) with h3 | h3
  · exact Or.inl ⟨_, h2, h3⟩
  · exact Or.inr ⟨_, fun m hm => (h2 m hm).symm, h3⟩

/-- There is a zero-dimensional metrizable space with a continuous weak selection such that the sets
with exactly three points have no continuous selection. The space is not weakly orderable. -/
theorem exists_zeroDimensional_space : ∃ (X : Type) (_ : TopologicalSpace X), MetrizableSpace X ∧
    ZeroDimensionalSpace X ∧ HasSelection (finiteFamily X 2) ∧ ¬ HasSelection (exactFamily X 3) ∧
    ¬ WeaklyOrderable X := by
  obtain ⟨Y₁, _, _, g₁, π₁, hg₁, hn₁, hc₁, he₁, ho₁, hs₁⟩ := exists_cut_lift Pt.isRotation_rot
    Pt.continuous_ht (fun _ => rfl) isShift_zero Pt.not_splits_rot
  obtain ⟨Y₂, _, _, g₂, π₂, hg₂, hn₂, hc₂, he₂, ho₂, hs₂⟩ := exists_cut_lift hg₁
    (t := fun y => (π₁ y).ht) (Pt.continuous_ht.comp hc₁) (fun y => by rw [he₁]; rfl)
    isShift_half hn₁
  obtain ⟨L, _, _, X, _, _, g, π₃, c, hg, hns, hc₃, he₃, ho₃, hcc, hinj, horb⟩ :=
    exists_injective_lift hg₂ hn₂
  let pr : X → Pt := fun x => π₁ (π₂ (π₃ x))
  have hpr : Continuous pr := hc₁.comp (hc₂.comp hc₃)
  have hpro : ClopenOver pr := ho₃.comp (ho₂.comp ho₁ hc₂) hc₃
  refine ⟨X, inferInstance, inferInstance, ?_, ?_, fun h => hns ?_, fun h => hns ?_⟩
  · rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
    refine isTopologicalBasis_of_isOpen_of_nhds (fun U hU => hU.2) fun y O hy hO => ?_
    obtain ⟨W₀, hW₀, hyW₀, V, hV, h1⟩ := hpro y O (hO.mem_nhds hy)
    obtain ⟨η, hη, h2⟩ := Pt.slab (pr y) hV
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (5 : ℝ) ^ (m + 1) < η := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 5 : ℝ) < 1)
      refine ⟨m, lt_of_le_of_lt ?_ hm⟩
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
    obtain ⟨n, hmn, h3⟩ := exists_cut (pr y).ht m
    have h4 : 1 / (5 : ℝ) ^ (n + 1) < η := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hmn))) hm
    obtain ⟨W₁, hW₁, hyW₁, h5⟩ : ∃ W : Set X, IsClopen W ∧ y ∈ W ∧ W ⊆ pr ⁻¹' V := by
      rcases h3 with h3 | h3
      · obtain ⟨W, hW, hyW, h5⟩ := hs₁ n (π₂ (π₃ y)) h3
        exact exists_clopen hpr h3 ⟨(fun x => π₂ (π₃ x)) ⁻¹' W, hW.preimage (hc₂.comp hc₃), hyW,
          fun z hz => h5 _ hz⟩ h2 h4
      · obtain ⟨W, hW, hyW, h5⟩ := hs₂ n (π₃ y) h3
        exact exists_clopen hpr h3 ⟨π₃ ⁻¹' W, hW.preimage hc₃, hyW, fun z hz => h5 _ hz⟩ h2 h4
    exact ⟨W₀ ∩ W₁, hW₀.inter hW₁, ⟨hyW₀, hyW₁⟩, fun z hz => h1 ⟨hz.1, h5 hz.2⟩⟩
  · have hne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hns ⟨∅, isOpen_empty, fun p => h.elim p, fun p => h.elim p⟩
    obtain ⟨_, -⟩ := exists_wellFoundedLT L
    have hprg : ∀ x, pr (g x) = (pr x).rot := fun x => by
      change π₁ (π₂ (π₃ (g x))) = _
      rw [he₃, he₂, he₁]
    -- different points that are not related in the arc space have different labels
    have hlab : ∀ y z : X, y ≠ z → ¬ (pr y).Beats (pr z) → ¬ (pr z).Beats (pr y) → c y ≠ c z := by
      intro y z hyz h1 h2 h3
      rcases horb y z h3 with h4 | h4 | h4
      · exact hyz (hinj y z h4.symm h3)
      · refine h1 ?_
        have h5 : pr z = (pr y).rot := by
          rw [← hprg]
          change π₁ (π₂ (π₃ z)) = π₁ (π₂ (π₃ (g y)))
          rw [h4, he₃]
        rw [h5]
        exact Pt.beats_rot _
      · refine h2 ?_
        have h5 : pr y = (pr z).rot := by
          rw [← hprg]
          change π₁ (π₂ (π₃ y)) = π₁ (π₂ (π₃ (g z)))
          rw [he₃, h4, hg₂.three]
        rw [h5]
        exact Pt.beats_rot _
    refine hasSelection_two
      (fun y z => (pr y).Beats (pr z) ∨ ¬ (pr z).Beats (pr y) ∧ Before (c y) (c z))
      (fun y z hyz => ?_) (fun y z hyz h => ?_)
    · by_cases h1 : (pr y).Beats (pr z)
      · have h2 := h1.asymm
        simp only [h1, h2, true_or, not_true, false_and, or_false, not_false_iff]
      · by_cases h2 : (pr z).Beats (pr y)
        · simp only [h1, h2, true_or, not_true, false_and, or_false]
        · simp only [h1, h2, false_or, not_false_iff, true_and]
          have h3 := hlab y z hyz h1 h2
          exact ⟨fun h => h.asymm, fun h => (before_or h3).resolve_right h⟩
    · obtain ⟨ε, hε, h1⟩ := Pt.beats_stable (pr y) (pr z)
      obtain ⟨ε', hε', h2⟩ := Pt.beats_stable (pr z) (pr y)
      have hball : ∀ x : X, IsOpen (pr ⁻¹' Metric.ball (pr x) (min ε ε')) := fun x =>
        Metric.isOpen_ball.preimage hpr
      have hx : ∀ x : X, x ∈ pr ⁻¹' Metric.ball (pr x) (min ε ε') := fun x =>
        Set.mem_preimage.2 (Metric.mem_ball_self (lt_min hε hε'))
      have h3 : ∀ y' ∈ pr ⁻¹' Metric.ball (pr y) (min ε ε'),
          ∀ z' ∈ pr ⁻¹' Metric.ball (pr z) (min ε ε'),
          ((pr y').Beats (pr z') ↔ (pr y).Beats (pr z)) ∧
            ((pr z').Beats (pr y') ↔ (pr z).Beats (pr y)) :=
        fun y' hy' z' hz' => ⟨h1 _ _ (lt_of_lt_of_le hy' (min_le_left _ _))
          (lt_of_lt_of_le hz' (min_le_left _ _)), h2 _ _ (lt_of_lt_of_le hz' (min_le_right _ _))
          (lt_of_lt_of_le hy' (min_le_right _ _))⟩
      rcases h with h | ⟨h, n, h4, h5⟩
      · exact ⟨_, _, hball y, hball z, hx y, hx z, fun y' hy' z' hz' =>
          Or.inl ((h3 y' hy' z' hz').1.2 h)⟩
      · have hcyl : ∀ x : X, IsOpen {x' | ∀ m ≤ n, c x' m = c x m} := by
          intro x
          have h6 : {x' | ∀ m ≤ n, c x' m = c x m} = ⋂ m ∈ Set.Iic n, {x' | c x' m = c x m} := by
            ext x'
            simp
          rw [h6]
          refine (Set.finite_Iic n).isOpen_biInter fun m _ => ?_
          exact (isOpen_discrete {c x m}).preimage ((continuous_apply m).comp hcc)
        refine ⟨_, _, (hball y).inter (hcyl y), (hball z).inter (hcyl z), ⟨hx y, fun _ _ => rfl⟩,
          ⟨hx z, fun _ _ => rfl⟩, fun y' hy' z' hz' => Or.inr ⟨?_, n, fun m hm => ?_, ?_⟩⟩
        · rw [(h3 y' hy'.1 z' hz'.1).2]
          exact h
        · rw [hy'.2 m hm.le, hz'.2 m hm.le]
          exact h4 m hm
        · rw [hy'.2 n le_rfl, hz'.2 n le_rfl]
          exact h5
  · exact exists_section_of_selection hg.cont hg.three hg.ne h
  · exact exists_section_of_order hg.cont hg.three hg.ne h

/-- The answer to Question 48 is negative, also for zero-dimensional metrizable spaces. -/
theorem question_48 : ¬ ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X], HasSelection (finiteFamily X 2) → HasSelection (exactFamily X 3) := by
  intro h
  obtain ⟨X, _, _, _, h1, h2, -⟩ := exists_zeroDimensional_space
  exact h2 (h X h1)

/-- A zero-dimensional metrizable space with a continuous weak selection need not be weakly
orderable. -/
theorem weak_orderability_zeroDimensional : ¬ ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X], HasSelection (finiteFamily X 2) → WeaklyOrderable X := by
  intro h
  obtain ⟨X, _, _, _, h1, -, h2⟩ := exists_zeroDimensional_space
  exact h2 (h X h1)

end ZeroDim

#print axioms ZeroDim.exists_zeroDimensional_space
#print axioms ZeroDim.question_48
#print axioms ZeroDim.weak_orderability_zeroDimensional
