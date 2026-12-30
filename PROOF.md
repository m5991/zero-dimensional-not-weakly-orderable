# A zero-dimensional metrizable space with a continuous weak selection and no selection for triples

## 1. Statement

All spaces are Hausdorff. For a space X let [X]ⁿ be the family of all subsets of X with exactly n points
and F_n(X) the family of all nonempty subsets with at most n points, both with the Vietoris topology. A
*continuous selection* for a family 𝒟 of nonempty subsets of X is a continuous map f : 𝒟 → X with f(S) ∈ S
for every S ∈ 𝒟. A *continuous weak selection* for X is a continuous selection for F_2(X). The space X is
*weakly orderable* if there is a linear order on X whose order topology is contained in the topology of X.
It is *zero-dimensional* if it has a base of clopen sets.

**Theorem.** There is a zero-dimensional metrizable space X such that

(a) X has a continuous weak selection;

(b) [X]³ has no continuous selection.

So X is not weakly orderable, and F_n(X) has no continuous selection for n ≥ 3.

*The question.* Question 48 of V. Gutev's survey *Extension of hyperspace selections* (arXiv:2310.19085v2)
reads: "Let X be a (zero-dimensional) metrizable space with a continuous weak selection. Then, is it true
that [X]³ also has a continuous selection?" In [MO] we gave a negative answer for metrizable spaces; the
space there is complete, but it contains arcs. The theorem gives the negative answer for zero-dimensional
metrizable spaces as well.

*What was known.* Every separable metrizable space with a continuous weak selection is weakly orderable
(Gutev 2007), and so is every metrizable space that is strongly zero-dimensional, that is, has covering
dimension 0; both facts are quoted from the survey. So the space X of the theorem is not separable, and it
is one more zero-dimensional metrizable space that is not strongly zero-dimensional. The first space of
this kind is due to P. Roy (1962).

*The plan.* We start from the space K of [MO], a metric space made of arcs, with a continuous map ρ of
order three. Three points in an orbit of ρ are related like rock, paper and scissors, and K contains no
open set with exactly one point of every orbit. We replace K by a zero-dimensional space X which lies over
K and inherits both properties. The method for this step is not ours, see Section 8. The proof below is
complete; nothing is used from [MO] or from the sources in Section 8 without a proof.

ℕ = {0, 1, 2, …}. A product of spaces has the product topology.

## 2. Rotations and labels

A *rotation* of a space X is a continuous map g : X → X with g³ = id and g(x) ≠ x for all x. Then the
orbit {x, gx, g²x} of a point has exactly three points. We say that X *splits* (under g) if there is an
open set A ⊂ X that contains exactly one point of every orbit. The complement of such a set A is g⁻¹(A) ∪
g⁻²(A), so A is also closed.

**Lemma 1.** Let g be a rotation of X. If [X]³ has a continuous selection, or if X is weakly orderable,
then X splits.

*Proof.* Let f be a continuous selection for [X]³. Let S(x) = {x, gx, g²x} and A = {x : f(S(x)) = x}.
Since S(gx) = S(x), the set A contains exactly one point of every orbit. Let x ∈ A. Choose disjoint open
sets O ∋ x and O′ ⊃ {gx, g²x}. If x′ is close enough to x, then x′ ∈ O, gx′ ∈ O′, g²x′ ∈ O′ and f(S(x′)) ∈
O. So f(S(x′)) = x′. Hence A is open. If X is weakly orderable, let A = {x : x < gx and x < g²x}. This set
is open, because {(a, b) : a < b} is open in X × X, and it contains exactly one point of every orbit. ∎

**Lemma 2 (sections in every neighbourhood).** Let g be a rotation of a space X, let G be a rotation of a
metrizable space E, and let Y ⊂ E with G(Y) ⊂ Y. Suppose that for every closed set F ⊂ E with F ∩ Y = ∅
there is a continuous map σ : X → E with σg = Gσ and σ(X) ∩ F = ∅. If Y splits under the restriction of G,
then X splits under g.

*Proof.* We have G(Y) = Y, because G³ = id. Let A be open in Y with exactly one point of every orbit. Then
A and Y ∖ A are closed in Y. So neither of them meets the closure of the other one in E. Metrizable spaces
are hereditarily normal, so there are disjoint open sets V ⊃ A and W ⊃ Y ∖ A of E. Let U = {z ∈ V : Gz ∈ W
and G²z ∈ W}. This set is open, and A ⊂ U, because Gy and G²y lie in Y ∖ A for y ∈ A. The set O = {z ∈ E :
z ∈ U or Gz ∈ U or G²z ∈ U} is open and contains Y. Let σ be the map for F = E ∖ O, and let A′ = σ⁻¹(U),
an open subset of X. For x ∈ X one of the points σ(x), Gσ(x) = σ(gx), G²σ(x) = σ(g²x) lies in U, because
σ(x) ∈ O. So one of the points x, gx, g²x lies in A′. If x ∈ A′, then σ(gx) and σ(g²x) lie in W, hence not
in U, and gx, g²x ∉ A′. ∎

**Lemma 3 (codes).** For every set P there are an infinite discrete space L and a map which assigns to
every family R = (R_p)_{p ∈ P} of closed sets R_p ⊂ (L^ℕ)^ℕ a sequence code(R) ∈ L^ℕ, in such a way that
different families have different codes.

*Proof.* Let L_0 be the disjoint union of P and ℕ, let L_{n+1} be the power set of L_n, and let L be the
disjoint union of the sets L_n. To a set T ⊂ L we assign the sequence whose n-th term is T ∩ L_n, regarded
as an element of L_{n+1}. This is an injective map from the power set of L to L^ℕ. For s = (s_0, s_1, …) ∈
(L^ℕ)^ℕ let s|n be the finite sequence of the first n terms of each of s_0, …, s_{n−1}; it determines n.
The sets {s′ : s′|n = s|n} form a base of neighbourhoods of s. Since L is infinite, there are only |L|
finite sequences of finite sequences in L. So the set of all pairs (p, s|n) has at most |P| · |L| = |L|
elements, because |P| ≤ |L|. So there is an injective map j from this set to L. For a family R of closed
sets let T(R) = {j(p, s|n) : p ∈ P, s ∈ R_p, n ∈ ℕ}. The set R_p is closed, so it consists of all s with
j(p, s|n) ∈ T(R) for all n. Hence T(R) determines R. Let code(R) be the sequence of the set T(R). ∎

Given such a coding, let B ⊂ L^ℕ be the set of all sequences c for which there are a family R of closed
sets with code(R) = c, an index p and a point s ∈ R_p with s_0 = c.

**Lemma 4.** Let R be a family of closed sets such that s_0 ∉ B for all p ∈ P and all s ∈ R_p. Then c =
code(R) is not in B, and s_0 ≠ c for all p ∈ P and all s ∈ R_p.

*Proof.* If s ∈ R_p and s_0 = c, then c ∈ B by the definition of B, but s_0 ∉ B by assumption. So s_0 ≠ c
for all p and s ∈ R_p. If c ∈ B, then there are R′, p and s ∈ R′_p with code(R′) = c and s_0 = c. Then R′
= R, a contradiction to what we have just shown. ∎

## 3. The space K

This is the space of [MO]. We repeat the definition and the facts that are needed. Let ℤ/3 = {0, 1, 2} be
the group with three elements. The set K consists of

* the *vertices* (x, j) with x ∈ ℝ and j ∈ ℤ/3, and
* the *arcs* A(x, y, j) = {(x, y, j, t) : 0 ≤ t ≤ 1}, for all real numbers x < y and all j ∈ ℤ/3.

The *ends* of the points of A(x, y, j) are the vertices (x, j) and (y, j + 1). They do not belong to the
arc. For p = (x, y, j, t) let

δ(p, (x, j)) = t + (y − x) and δ(p, (y, j + 1)) = (1 − t) + (y − x).

A vertex v is the only end of itself, and δ(v, v) = 0. Two points that do not lie on the same arc have at
most one common end. The distance d(p, q) is |t − t′| for two points (x, y, j, t) and (x, y, j, t′) of the
same arc. If p and q do not lie on the same arc and have a common end v, it is min{1, δ(p, v) + δ(q, v)}.
In all other cases it is 1. If v ≠ w are the two ends of a point p, then

(1) δ(p, v) + δ(p, w) ≥ 1.

*d is a metric.* We check the triangle inequality d(p, s) ≤ d(p, q) + d(q, s); the rest is clear. We may
assume that both numbers on the right are less than 1. If p and q lie on the same arc with the end v, then
|δ(p, v) − δ(q, v)| = d(p, q). If the three points lie on one arc, the inequality is clear. If p and q lie
on one arc and s does not, then q and s have a common end v with d(q, s) = δ(q, v) + δ(s, v), and d(p, s)
≤ δ(p, v) + δ(s, v) ≤ d(p, q) + d(q, s). The case of q and s on one arc is the same. In the remaining case
p and q have a common end v, and q and s a common end w, with d(p, q) = δ(p, v) + δ(q, v) and d(q, s) =
δ(q, w) + δ(s, w). If v = w, then d(p, s) ≤ δ(p, v) + δ(s, v); this is also true if p and s lie on the
same arc. If v ≠ w, then the right side is at least δ(q, v) + δ(q, w) ≥ 1.

Let B(p, ε) be the open ball. The definition of d gives:

(2) If v is a vertex and 0 < ε ≤ 1, then B(v, ε) consists of v and of all points p of arcs that have the
end v and satisfy δ(p, v) < ε. The arcs A(x, y, j) that contain such points satisfy y − x < ε.

(3) If p ∈ A(x, y, j) and 0 < ε ≤ min{1, y − x}, then B(p, ε) ⊂ A(x, y, j). So every arc is open. By (2)
it is also closed.

The map ρ with ρ(x, j) = (x, j + 1) and ρ(x, y, j, t) = (x, y, j + 1, t) is an isometry and a rotation of
K.

**Lemma 5.** K does not split under ρ.

*Proof.* Suppose that A is open and contains exactly one point of every orbit. Then A is clopen. For x ∈ ℝ
let s(x) ∈ ℤ/3 be the number with (x, s(x)) ∈ A, and let ε(x) ∈ (0, 1] be such that B((x, s(x)), ε(x)) ⊂
A. Let x < y and y − x < min{ε(x), ε(y)}. The point (x, y, s(x), 0) has the distance y − x from (x, s(x)),
so it lies in A. As the arcs are connected and A is clopen, A(x, y, s(x)) ⊂ A. The point (x, y, s(y) − 1,
1) has the distance y − x from (y, s(y)), so in the same way A(x, y, s(y) − 1) ⊂ A. Since A contains only
one point of every orbit, s(y) = s(x) + 1. Now ℝ is the union of the countably many sets {x : s(x) = i,
ε(x) > 1/n} with i ∈ ℤ/3 and n ≥ 1. One of them is uncountable and contains two numbers x < y with y − x <
1/n. Then s(x) = s(y), a contradiction. ∎

**Height.** Let h(p) = 0 for a vertex p, and h(p) = min{t, 1 − t} + (y − x) for p = (x, y, j, t). So h(p)
is the least of the numbers δ(p, v), where v is an end of p. Clearly h(ρ(p)) = h(p). If d(p, q) < 1, then

(4) |h(p) − h(q)| ≤ d(p, q).

This is clear on one arc. If d(p, q) = δ(p, v) + δ(q, v), then 0 ≤ h(p) ≤ δ(p, v) and 0 ≤ h(q) ≤ δ(q, v).
So h is continuous. For real numbers a < b let H(a, b) = {q ∈ K : a < h(q) < b}.

**Lemma 6 (slabs).** Let p ∈ K and let V be a neighbourhood of p. There is η > 0 such that for all real
numbers a < h(p) < b with b − a < η there is an open set V′ with p ∈ V′ ⊂ V ∩ H(a, b) for which H(a, b) ∖
V′ is open as well.

*Proof.* Let 0 < ε ≤ 1/2 with B(p, ε) ⊂ V.

*p is a vertex.* Then h(p) = 0. Let η = ε. If a < 0 < b and b − a < η, then b < ε ≤ 1/2. Every point q of
H(a, b) has an end v with δ(q, v) = h(q) < b. So H(a, b) is the union of the balls B(v, b) over all
vertices v, by (2) and because h(q) ≤ δ(q, v) for every end v of q. These balls are pairwise disjoint: a
point in B(v, b) ∩ B(w, b) with v ≠ w would have the ends v and w, and δ(q, v) + δ(q, w) < 2b ≤ 1 would
contradict (1). So V′ = B(p, b) has the required properties.

*p = (x, y, j, t).* Let A be the arc of p. It is clopen. On A we have h = min{t′, 1 − t′} + (y − x), where
t′ is the parameter. Let a < h(p) < b.

* If t = 1/2, let η = ε and V′ = H(a, b) ∩ A. For a point of V′ the number min{t′, 1 − t′} differs from
  1/2 by less than ε, so |t′ − 1/2| < ε and V′ ⊂ B(p, ε). The set H(a, b) ∖ V′ = H(a, b) ∖ A is open.
* If t < 1/2, let η = min{ε, 1/2 − t}. Then b − (y − x) < t + η ≤ 1/2, so H(a, b) ∩ A contains no point
  with t′ = 1/2. Let V′ be the part of H(a, b) ∩ A with t′ < 1/2. On V′ we have |t′ − t| = |h − h(p)| < ε,
  so V′ ⊂ B(p, ε). The rest of H(a, b) consists of the open sets H(a, b) ∖ A and {t′ > 1/2} ∩ H(a, b) ∩ A.
* The case t > 1/2 is symmetric. ∎

**The relation.** To a vertex p = (x, j) we assign the interval I(p) = [x, x] with the label ℓ_p(x) = j.
To a point p ∈ A(x, y, j) we assign I(p) = [x, y] with the labels ℓ_p(x) = j and ℓ_p(y) = j + 1. So the
ends of p are the vertices (u, ℓ_p(u)), where u is an end point of I(p). If u and u′ are common end points
of I(p) and I(q), then

(5) ℓ_q(u) − ℓ_p(u) = ℓ_q(u′) − ℓ_p(u′),

because for u ≠ u′ both p and q lie on arcs over the same interval. We write p → q if I(p) and I(q) have a
common end point u with ℓ_q(u) = ℓ_p(u) + 1. By (5) this does not depend on u. So p → q and q → p exclude
each other, because 1 ≠ −1 in ℤ/3. Always p → ρ(p).

**Lemma 7.** For all p, q ∈ K there is ε > 0 such that p′ → q′ if and only if p → q, whenever d(p′, p) < ε
and d(q′, q) < ε.

*Proof.* If u is an end point of I(p) and p′ is close enough to p, then u is an end point of I(p′) and
ℓ_{p′}(u) = ℓ_p(u). This follows from (3) for a point p of an arc, and from (2) with ε = 1 for a vertex.
So if I(p) and I(q) have a common end point u, both statements are decided at u, with the same labels. If
I(p) and I(q) have no common end point, then neither p → q nor q → p. By (2) and (3), every end point of
I(p′) is as close as we like to an end point of I(p) if p′ is close enough to p. So for small ε the
intervals I(p′) and I(q′) have no common end point, and p′ → q′ is false too. ∎

## 4. Cuts on the line

Let θ ∈ {0, 5/2}. For m ∈ ℕ and x ∈ ℝ let w_m(x) = 5^(m+1) x − θ. Let

* U_m = U_m(θ) be the set of all x such that k < w_m(x) < k + 1 for an integer k ≡ 1, 2 or 3 (mod 5), and
* S_m = S_m(θ) be the set of all x such that w_m(x) is an integer that is not divisible by 5.

**Lemma 8.** (a) U_m is open, and its closure is contained in U_m ∪ S_m.

(b) If x ∈ S_i and j > i, then w_j(x) is an integer divisible by 5. So S_i ∩ S_j = ∅ for i ≠ j, and S_i ∩
U_j = ∅ for i ≤ j.

(c) For every integer k the set {x : k < w_m(x) < k + 1} is an open interval of length 5^(−m−1).

(d) For every x ∈ ℝ and N ∈ ℕ there are m ≥ N and θ ∈ {0, 5/2} with x ∈ U_m(θ).

*Proof.* (a) U_m is a union of open intervals. If w_m(x) is not an integer and x ∉ U_m, then x has a
neighbourhood that is disjoint from U_m. The same is true if w_m(x) = k ∈ 5ℤ, because near x only the
intervals with the numbers k − 1 ≡ 4 and k ≡ 0 occur. (b) We have w_j(x) = 5^(j−i) w_i(x) + θ(5^(j−i) −
1). The first term is divisible by 5, because w_i(x) is an integer. So is the second one, because 5^n − 1
is even. In particular x ∉ S_j and x ∉ U_j. Also x ∉ U_i, because w_i(x) is an integer. (c) is clear. (d)
Let w = 5^(N+1) x. *If 2w is not an integer,* let k be the integer part of w. For k ≡ 1, 2, 3 we have x ∈
U_N(0). The integer part of w − 5/2 is k − 3 or k − 2, and w − 5/2 is not an integer. For k ≡ 0 or 4 both
numbers k − 3 and k − 2 are congruent to 1, 2 or 3, and x ∈ U_N(5/2). *If w is an integer,* then 5w − 5/2
lies between 5w − 3 and 5w − 2, and x ∈ U_{N+1}(5/2). *If w − 1/2 is an integer q,* then 5w lies between
5q + 2 and 5q + 3, and x ∈ U_{N+1}(0). ∎

## 5. The first lift

We call a continuous map π : Y → X *clopen over X* if for every y ∈ Y and every neighbourhood O of y there
are a clopen set W ∋ y of Y and a neighbourhood V of π(y) with W ∩ π⁻¹(V) ⊂ O. If ϱ : Z → Y and π : Y → X
are clopen over Y and over X, then πϱ is clopen over X. (Given z and O, choose W and V for ϱ, then W′ and
V′ for π and the neighbourhood V of ϱ(z). Then W ∩ ϱ⁻¹(W′) and V′ are as required.)

**Proposition 9.** Let g be a rotation of a metrizable space X that does not split. For i ∈ ℕ let u_i : X
→ [0, ∞) be continuous with u_i g = u_i, let U_i = {x : u_i(x) > 0}, and let S_i ⊂ X be a set with g(S_i)
= S_i. Suppose that

(i) the closure of U_i is contained in U_i ∪ S_i;

(ii) S_i ∩ S_j = ∅ for i ≠ j;

(iii) S_i ∩ U_j = ∅ for i ≤ j.

Then there are a metrizable space Y with a rotation G that does not split and a continuous map π : Y → X
that is clopen over X, with πG = gπ, such that every point of π⁻¹(U_i) has a clopen neighbourhood that is
contained in π⁻¹(U_i).

*Proof.* Let L, code and B be as in Section 2 for the index set P = X.

*The space E.* On J = [0, ∞) × L^ℕ let e((r, c), (r′, c′)) = |r − r′| if c = c′, and = r + r′ if c ≠ c′.
This is a pseudometric (a hedgehog whose centre is the class of all pairs (0, c)). Let E be the set X ×
(L^ℕ)^ℕ. We write its points as (x, a) with a = (a_0, a_1, …), a_i ∈ L^ℕ. The topology of E is the
coarsest one for which the maps (x, a) ↦ x, (x, a) ↦ a and (x, a) ↦ (u_i(x), a_i) ∈ J, for all i ∈ ℕ, are
continuous. So E is homeomorphic to a subspace of the product X × (L^ℕ)^ℕ × J^ℕ of countably many
pseudometrizable spaces. It is Hausdorff because of the first two factors. So E is metrizable. The map
G(x, a) = (gx, a) is a rotation of E; it is continuous because u_i g = u_i.

*The space Y.* Let Y be the set of all (x, a) ∈ E such that for every i ∈ ℕ

* a_i ∈ B if x ∈ S_i, and
* a_i ∉ B if x ∈ U_i.

By (iii) the two conditions do not contradict each other. We have G(Y) ⊂ Y. Let π(x, a) = x.

*Sections.* We verify the condition of Lemma 2. Let F ⊂ E be closed with F ∩ Y = ∅. We choose sequences
a_0, a_1, … ∈ L^ℕ ∖ B one after the other such that for every i:

(6) If x ∈ S_i and s ∈ (L^ℕ)^ℕ with s_0 = a_i, then (x, (a_0, …, a_{i−1}, s_0, s_1, …)) ∉ F.

Let a_0, …, a_{i−1} ∉ B be chosen. For x ∉ S_i let R_x = ∅. For x ∈ S_i let R_x be the set of all s ∈
(L^ℕ)^ℕ with (x, (a_0, …, a_{i−1}, s_0, s_1, …)) ∈ F. This set is closed, because the map s ↦ (x, (a_0, …,
a_{i−1}, s_0, s_1, …)) from (L^ℕ)^ℕ to E is continuous: for j ≥ i we have u_j(x) = 0 by (iii), so the
image in the j-th space J is always a point of the form (0, c), and all these points have the distance 0
from each other. Let s ∈ R_x. If s_0 were in B, then the point (x, (a_0, …, a_{i−1}, s_0, s_1, …)) would
lie in Y: by (ii) the point x does not lie in S_j for j ≠ i, by (iii) it does not lie in U_j for j ≥ i,
and a_j ∉ B for j < i. This is impossible because F ∩ Y = ∅. So s_0 ∉ B, and Lemma 4 can be applied to the
family R = (R_x). It gives a_i = code(R) ∉ B with s_0 ≠ a_i for all x ∈ S_i and s ∈ R_x. This is (6).
Since (6) speaks about all sequences s with s_0 = a_i, the later choices cannot destroy it.

Let a = (a_0, a_1, …) and σ(x) = (x, a). The map σ : X → E is continuous, since x ↦ (u_i(x), a_i) is
continuous for every i, and σg = Gσ. Let x ∈ X. If x ∈ S_i for some i, then σ(x) ∉ F by (6) with s = (a_i,
a_{i+1}, …). If x lies in no S_i, then σ(x) ∈ Y, because no a_i lies in B, and again σ(x) ∉ F. By Lemma 2,
Y does not split.

*Sheets.* For i ∈ ℕ and c ∈ L^ℕ ∖ B the set Y(i, c) = {(x, a) ∈ Y : x ∈ U_i, a_i = c} is clopen in Y. It
is open: if (x, a) ∈ Y(i, c) and the distance of (u_i(x′), a′_i) and (u_i(x), a_i) in J is less than
u_i(x), then a′_i = a_i and u_i(x′) > 0. It is closed: if (x, a) ∈ Y lies in its closure, then a_i = c,
and x ∈ U_i ∪ S_i by (i); but x ∈ S_i would give a_i ∈ B, while c ∉ B. If x ∈ U_i, then a_i ∉ B. So the
sets Y(i, c) cover π⁻¹(U_i).

*π is clopen over X.* Let y = (x, a) ∈ Y. By the definition of the topology it is enough to consider
neighbourhoods O of three kinds, because finite intersections of sets W ∩ π⁻¹(V) are again of this form.
If O = π⁻¹(V), there is nothing to do. If O = {(x′, a′) ∈ Y : a′_i(k) = a_i(k)} with i, k ∈ ℕ, then O is
clopen. Let O be the set of all (x′, a′) ∈ Y for which (u_i(x′), a′_i) and (u_i(x), a_i) have a distance
less than ε in J. If u_i(x) > 0, then a_i ∉ B, and we take the sheet W = Y(i, a_i) and V = {x′ : |u_i(x′)
− u_i(x)| < ε}. If u_i(x) = 0, let W = Y and V = {x′ : u_i(x′) < ε}. In both cases W ∩ π⁻¹(V) ⊂ O. ∎

## 6. The second lift

**Proposition 10.** Let g be a rotation of a metrizable space X that does not split. Then there are a
discrete space L, a metrizable space Y with a rotation G that does not split, a continuous map π : Y → X
that is clopen over X, with πG = gπ, and a continuous map c : Y → L^ℕ such that any two points y, z ∈ Y
with c(y) = c(z) lie in the same orbit of G.

*Proof.* Let L and code be as in Lemma 3 for the index set P = X. The space X is not empty, because the
empty space splits. For every c ∈ L^ℕ we choose a point w(c) ∈ X as follows. If c = code(R) for a family R
of closed sets, and if there are p ∈ X and s ∈ R_p with s_0 = c, let w(c) be such a point p. (The family R
is determined by c.) Otherwise let w(c) be any point of X. Let E = X × L^ℕ, G(x, c) = (gx, c) and

Y = {(x, c) ∈ E : x ∈ {w(c), g(w(c)), g²(w(c))}}.

Let π and c be the two projections of Y. If c(y) = c(z), then y and z lie in one orbit.

Let F ⊂ E be closed with F ∩ Y = ∅. Let R_x = {s ∈ (L^ℕ)^ℕ : (x, s_0) ∈ F} for x ∈ X. These sets are
closed. Let c = code(R) and σ(x) = (x, c). Suppose that σ(x) ∈ F for some x ∈ X. Then s = (c, c, c, …)
lies in R_x, and s_0 = c. So p = w(c) was chosen such that there is s ∈ R_p with s_0 = c. This means that
(w(c), c) ∈ F. But (w(c), c) ∈ Y, a contradiction. So σ(X) ∩ F = ∅. Clearly σ is continuous and σg = Gσ.
By Lemma 2, Y does not split.

A base of neighbourhoods of (x, c) in Y is given by the sets W ∩ π⁻¹(V), where V is a neighbourhood of x
and W = {(x′, c′) ∈ Y : c′(k) = c(k) for k < n}. The sets W are clopen. So π is clopen over X. ∎

## 7. Proof of the theorem

*The space X.* We begin with K, the rotation ρ and the height h. For θ = 0 let u_i(p) be the distance of
h(p) from ℝ ∖ U_i(θ), and let S_i = h⁻¹(S_i(θ)). Then {u_i > 0} = h⁻¹(U_i(θ)), and the conditions of
Proposition 9 follow from Lemma 8 (a) and (b). By Lemma 5, K does not split. So Proposition 9 gives a map
π_1 : X_1 → K. Now we apply Proposition 9 to X_1, with θ = 5/2 and with h ∘ π_1 in place of h; this
function is invariant under the rotation of X_1, because hρ = h. We obtain π_2 : X_2 → X_1. Finally we
apply Proposition 10 to X_2 and obtain π_3 : X → X_2 and c : X → L^ℕ. Let g be the rotation of X and π =
π_1 π_2 π_3 : X → K. Then X is metrizable and does not split, πg = ρπ, and π is clopen over K. Moreover:

(7) If y ∈ X and h(π(y)) ∈ U_m(θ), with θ ∈ {0, 5/2}, then y has a clopen neighbourhood W such that
h(π(z)) ∈ U_m(θ) for all z ∈ W.

This is the last statement of Proposition 9 for π_1 or for π_2; the clopen neighbourhood in X_1 or X_2 is
pulled back to X.

*X is zero-dimensional.* Let y ∈ X, let O be a neighbourhood of y, and let p = π(y). Since π is clopen
over K, there are a clopen set W_0 ∋ y and a neighbourhood V of p with W_0 ∩ π⁻¹(V) ⊂ O. Let η be the
number of Lemma 6 for p and V. Choose N with 5^(−N−1) < η, and by Lemma 8 (d) choose m ≥ N and θ with h(p)
∈ U_m(θ). Let W_1 be a clopen neighbourhood of y as in (7). For an integer k let J_k be the interval {x ∈
ℝ : k < w_m(x) < k + 1}. If z ∈ W_1, then h(π(z)) lies in exactly one interval J_k, and k ≡ 1, 2 or 3 (mod
5). Let k be the number that belongs to z = y, and J_k = (a, b). Then b − a = 5^(−m−1) < η, and Lemma 6
gives an open set V′ with p ∈ V′ ⊂ V ∩ H(a, b) such that H(a, b) ∖ V′ is open. Let W_2 = W_1 ∩ π⁻¹(V′).
This set is open and contains y. It is also closed, because W_1 ∖ W_2 is the union of the open sets W_1 ∩
π⁻¹(H(a, b) ∖ V′) and {z ∈ W_1 : h(π(z)) ∈ J_{k′}} with k′ ≠ k. So W_0 ∩ W_2 is a clopen set with y ∈ W_0
∩ W_2 ⊂ W_0 ∩ π⁻¹(V) ⊂ O.

*X has a continuous weak selection.* We choose a linear order on L. Let y and z be two different points of
X. If π(y) → π(z), we choose y. If π(z) → π(y), we choose z. Suppose that neither is the case. Then c(y) ≠
c(z). Otherwise y and z would lie in one orbit of g, so z = gy or y = gz, hence π(z) = ρ(π(y)) or π(y) =
ρ(π(z)), and π(y) → π(z) or π(z) → π(y). Let n be the first index at which c(y) and c(z) differ. We choose
the point with the smaller term at the index n. So we have chosen exactly one of the points y and z. If y′
is close enough to y and z′ is close enough to z, then the choice from {y′, z′} is made in the same way:
the relation → does not change, by the continuity of π and by Lemma 7 for the pairs (π(y), π(z)) and
(π(z), π(y)), and the first n + 1 terms of c do not change because c is continuous and L is discrete.

Let f({y}) = y, and for y ≠ z let f({y, z}) be the chosen point. The map f : F_2(X) → X is continuous. At
{y, z} with y ≠ z, let y be chosen, let U be a neighbourhood of y, and let U_y ⊂ U and U_z be disjoint
neighbourhoods of y and z such that y′ is chosen from {y′, z′} for all y′ ∈ U_y and z′ ∈ U_z. If S ∈
F_2(X) is contained in U_y ∪ U_z and meets both sets, then f(S) ∈ U_y ⊂ U. At {y}: if U is a neighbourhood
of y and S ⊂ U, then f(S) ∈ U. This proves (a).

*[X]³ has no continuous selection,* and X is not weakly orderable: this follows from Lemma 1, because X
does not split. If F_n(X) had a continuous selection for some n ≥ 3, one could restrict it to [X]³. This
proves (b). ∎

## 8. Sources of the method

*The lifts.* The method of Sections 2, 4 and 5 (labels chosen by a diagonal argument, cuts of an interval
in two sequences, and a section in every neighbourhood of Y) is taken from the note *Metrizable spaces
with a clopen basis and prescribed covering dimension* in the public project topology-by-example
(https://github.com/DRMacIver/topology-by-example, file
notes/open-problems-survey/metric-dimension-gaps.md, December 2026). That note uses it to construct
zero-dimensional metrizable spaces of every covering dimension. It names J. Kulesza's variation of a
construction of S. Mrówka as its starting point. The new points here are the rotation, Lemma 2, which
replaces covering dimension by splitting, and the slabs in K, which replace the intervals of the line.

*The second lift.* That a subspace Y of X × L^ℕ can be chosen by a diagonal argument in such a way that
the projection to L^ℕ is injective and the dimension does not drop is Theorem 1 in *Weakly orderable
metrizable spaces that are not strongly zero-dimensional* by Claude and Cinna Davis
(https://github.com/1337isnot1337/solved-conjectures, folder results/weak-selections-metrizable, 27
December 2026). Our Section 6 is the same idea for spaces with a rotation. That paper answers Questions
14, 15 and 16 of the survey. Its space is weakly orderable, so it does not answer Question 48.

*The space K* and Lemmas 5 and 7 are from [MO].

[MO] A complete metric space with a continuous weak selection that is not weakly orderable,
https://github.com/m5991/metrizable-not-weakly-orderable, 30 December 2026.
