import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Triangle argument: prefix exchanges and layer counts

We work after relabelling the distinguished, competing and remaining coordinates
as 0, 1 and 2. The additive map ρ records classes modulo the vertex lattice.
Here G is an ambient group such as ℝ³/ℤ³. The paper's finite group ℤH/ℤ³
sits inside it, and its subset G_* is represented by the finite set pool.
We use the absence of an interior representative and the side inequalities
for two short words. The results here concern the prefix argument only.
-/

namespace T3

abbrev V := Fin 3 → ℝ

variable {G : Type*} [AddCommGroup G]
variable {H : AddSubmonoid V} {ρ : V →+ G} {h x y p q : V}

/-- A subword and its complement, including coordinate bounds. -/
structure Part (H : AddSubmonoid V) (x p : V) : Prop where
  mem : p ∈ H
  rest : x - p ∈ H
  lo : ∀ i, 0 ≤ p i
  hi : ∀ i, p i ≤ x i

/-- Data for two of the three words in the short-pair case. -/
structure Pair (H : AddSubmonoid V) (ρ : V →+ G) (h x y : V) : Prop where
  hole : ∀ z ∈ H, ρ z = ρ h → z 0 < h 0 → z 1 < h 1 → z 2 < h 2 → False
  classX : ρ x = ρ h
  classY : ρ y = ρ h
  first : x 0 = h 0
  second : y 1 = h 1
  off : x 1 < h 1
  third : x 2 + y 2 < h 2

/-- The two exchanges force opposite inequalities at the two competing
coordinates. Both exchanged words are constructed inside the proof. -/
theorem swap_forces (d : Pair H ρ h x y) (a : Part H x p) (b : Part H y q)
    (gap : p 0 + y 0 < h 0) (same : ρ p = ρ q) :
    p 0 ≤ q 0 ∧ q 1 ≤ p 1 := by
  have hz₁ : x - p + q ∈ H := H.add_mem a.rest b.mem
  have hz₂ : y - q + p ∈ H := H.add_mem b.rest a.mem
  have hc₁ : ρ (x - p + q) = ρ h := by
    rw [map_add, map_sub, same, sub_add_cancel, d.classX]
  have hc₂ : ρ (y - q + p) = ρ h := by
    rw [map_add, map_sub, same, sub_add_cancel, d.classY]
  have hs : h 1 ≤ (y - q + p) 1 := by
    by_contra! bad
    refine d.hole _ hz₂ hc₂ ?_ bad ?_
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith only [b.lo 0, gap]
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith only [b.lo 2, a.hi 2, d.third]
  simp only [Pi.add_apply, Pi.sub_apply] at hs
  constructor
  · by_contra! bad
    apply d.hole _ hz₁ hc₁
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith only [d.first, bad]
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith only [d.off, hs, d.second]
    · simp only [Pi.add_apply, Pi.sub_apply]
      linarith only [a.lo 2, b.hi 2, d.third]
  · linarith only [hs, d.second]

/-- Mixed word away from a strict minimum. Coordinate 0 is j, x is W_j, y is the mixed W_i.
The integer parts are U and t with common fractional part f. -/
theorem middle_layer (d : Pair H ρ h x y) (a : Part H x p) (b : Part H y q)
    {U t m : ℕ} {f : ℝ} (hf : f < 1)
    (hh : h 0 = U + f) (hy : y 0 = t + f)
    (hm : t < m) (hu : m + t < U)
    (pl : (m : ℝ) ≤ p 0) (pu : p 0 < (m : ℝ) + 1) :
    ρ p ≠ ρ q := by
  have hlo : (t : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hhi : (m : ℝ) + t + 1 ≤ U := by exact_mod_cast Nat.succ_le_of_lt hu
  have gap : p 0 + y 0 < h 0 := by linarith only [pu, hh, hy, hhi]
  intro same
  have le := (swap_forces d a b gap same).1
  linarith only [le, b.hi 0, hy, hf, hlo, pl]

/-- One remaining mixed word. Coordinate 0 is i and coordinate 1 is s. The disjunction
corresponds to s = k (small competing coordinate) or s = j (positive L).
The competing subword is a scalar fraction of the pure word. -/
theorem mixed_pure (d : Pair H ρ h x y) (a : Part H x p) (b : Part H y q)
    {Bsmall Blarge t : ℝ} (lo : Bsmall < p 0) (hi : p 0 < h 0 - Blarge)
    (hB : y 0 ≤ Blarge) (ht : t ≤ 1) (pureWord : q = t • y)
    (hpos : 0 < h 1)
    (order : y 0 ≤ Bsmall ∨ y 0 * p 1 < h 1 * p 0) :
    ρ p ≠ ρ q := by
  intro same
  obtain ⟨h₀, h₁⟩ := swap_forces d a b (by linarith only [hi, hB]) same
  rw [pureWord, Pi.smul_apply, smul_eq_mul] at h₀ h₁
  have hy : 0 ≤ y 0 := (b.lo 0).trans (b.hi 0)
  rcases order with small | slope
  · have hle : t * y 0 ≤ y 0 := mul_le_of_le_one_left hy ht
    linarith only [h₀, hle, lo, small]
  · rw [d.second] at h₁
    have hle : h 1 * p 0 ≤ y 0 * p 1 := calc
      _ ≤ h 1 * (t * y 0) := mul_le_mul_of_nonneg_left h₀ hpos.le
      _ = y 0 * (t * h 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hy
    exact slope.not_ge hle

/-- First strict crossing of a positive integer layer occurs after at least
two letters and lands strictly below the next layer. -/
theorem first_crossing (w : ℕ → ℝ) {N m : ℕ}
    (hzero : w 0 = 0) (step : ∀ i < N, w (i + 1) < w i + 1)
    (hm : 0 < m) (hend : (m : ℝ) < w N) :
    ∃ i, 2 ≤ i ∧ i ≤ N ∧ (m : ℝ) < w i ∧ w i < (m : ℝ) + 1 := by
  classical
  have hex : ∃ i : ℕ, (m : ℝ) < w i := ⟨N, hend⟩
  let i := Nat.find hex
  have hi : i ≤ N := Nat.find_min' hex hend
  have above : (m : ℝ) < w i := Nat.find_spec hex
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  have hn : i ≠ 0 := by
    intro e
    rw [e, hzero] at above
    linarith
  have ht : 2 ≤ i := by
    by_contra! bad
    have e : i = 1 := by omega
    rw [e] at above
    have hstep := step 0 (by omega)
    rw [hzero] at hstep
    norm_num at hstep
    linarith
  have prev : w (i - 1) ≤ m :=
    le_of_not_gt (Nat.find_min hex (show i - 1 < i by omega))
  have bound := step (i - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at bound
  exact ⟨i, ht, hi, above, by linarith⟩

/-- Prefix data supplied by a fixed ordering of an Apéry word. -/
structure Chain (H : AddSubmonoid V) (ρ : V →+ G) (x : V)
    (P : ℕ → V) (N : ℕ) (pool : Finset G) : Prop where
  zero : P 0 0 = 0
  finish : P N = x
  step : ∀ i < N, P (i + 1) 0 < P i 0 + 1
  part : ∀ i ≤ N, Part H x (P i)
  good : ∀ i, 2 ≤ i → i ≤ N → ρ (P i) ∈ pool
  inj : ∀ i j, 2 ≤ i → i ≤ N → 2 ≤ j → j ≤ N → ρ (P i) = ρ (P j) → i = j

variable {P : ℕ → V} {N : ℕ} {pool old : Finset G}

/-- Count one fresh class per internal integer layer. The open interval
and truncated natural subtraction cover the empty-interval case too. -/
theorem count_layers (C : Chain H ρ x P N pool) (sub : old ⊆ pool)
    (l u : ℕ) (reach : (u : ℝ) ≤ x 0)
    (reject : ∀ m : ℕ, l < m → m < u → ∀ i, 2 ≤ i → i ≤ N →
      (m : ℝ) < P i 0 → P i 0 < (m : ℝ) + 1 → ρ (P i) ∉ old) :
    old.card + (u - l - 1) ≤ pool.card := by
  classical
  let layers := Finset.Ioo l u
  have cross (m : ℕ) (hm : m ∈ layers) :
      ∃ i, 2 ≤ i ∧ i ≤ N ∧ (m : ℝ) < P i 0 ∧ P i 0 < (m : ℝ) + 1 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hm
    apply first_crossing (fun i => P i 0) C.zero C.step (by omega : 0 < m)
    rw [C.finish]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr hu) reach
  choose! idx hs using cross
  let g : ℕ → G := fun m => ρ (P (idx m))
  have inj : Set.InjOn g layers := by
    intro a ha b hb eq
    obtain ⟨al, au, a₀, a₁⟩ := hs a ha
    obtain ⟨bl, bu, b₀, b₁⟩ := hs b hb
    have same := C.inj _ _ al au bl bu eq
    rw [same] at a₀ a₁
    rcases lt_trichotomy a b with h | h | h
    · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact h
    · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
  have disj : Disjoint old (layers.image g) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hm
    obtain ⟨il, iu, p₀, p₁⟩ := hs m hm
    exact reject m hl hu _ il iu p₀ p₁ hz
  have incl : old ∪ layers.image g ⊆ pool := by
    apply Finset.union_subset sub
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    exact C.good _ (hs m hm).1 (hs m hm).2.1
  have bound := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_iff.mpr inj] at bound
  simpa only [layers, Nat.card_Ioo] using bound

/-- Mixed word away from a strict minimum with counting. Each old class has a representative from
the competing word. The other classes are obtained by explicit crossings. -/
theorem middle_count (d : Pair H ρ h x y) (C : Chain H ρ x P N pool)
    (sub : old ⊆ pool) (rep : ∀ z ∈ old, ∃ q, Part H y q ∧ ρ q = z)
    {U t : ℕ} {f : ℝ} (hf₀ : 0 ≤ f) (hf : f < 1)
    (hh : h 0 = U + f) (hy : y 0 = t + f) :
    old.card + (U - 2*t - 1) ≤ pool.card := by
  rw [show U - 2*t - 1 = U - t - t - 1 by omega]
  apply count_layers C sub t (U - t)
  · have hle : ((U - t : ℕ) : ℝ) ≤ U := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [hle, hf₀, d.first, hh]
  · intro m hl hu i _ iu pl pu mem
    obtain ⟨q, b, eq⟩ := rep _ mem
    exact middle_layer d (C.part i iu) b hf hh hy hl (by omega) pl.le pu eq.symm

/-- A class represented in one of the two pure words with one remaining mixed word.
For each competitor the last two coordinates may be relabelled together
with H and ρ. The class and the first coordinate do not change. -/
def PureRival (ρ : V →+ G) (P : ℕ → V) (N : ℕ)
    (Bsmall Blarge : ℝ) (z : G) : Prop :=
  ∃ (H' : AddSubmonoid V) (ρ' : V →+ G) (h' x' y' q' : V) (t : ℝ) (P' : ℕ → V),
    Pair H' ρ' h' x' y' ∧ Part H' y' q' ∧ ρ' q' = z ∧
    t ≤ 1 ∧ q' = t • y' ∧ 0 < h' 1 ∧ h' 0 = P N 0 ∧ y' 0 ≤ Blarge ∧
    ∀ i, 2 ≤ i → i < N → Part H' x' (P' i) ∧ ρ' (P' i) = ρ (P i) ∧
      P' i 0 = P i 0 ∧ (y' 0 ≤ Bsmall ∨ y' 0 * P' i 1 < h' 1 * P' i 0)

/-- One remaining mixed word with counting. The shared endpoint is handled separately
by injectivity of the prefix classes, including the final class. -/
theorem mixed_count (C : Chain H ρ x P N pool) (sub : old ⊆ pool)
    {Bsmall Blarge : ℝ} {l u : ℕ}
    (floor_lt : Bsmall < (l : ℝ) + 1) (hB : 0 ≤ Blarge)
    (hu : (u : ℝ) = x 0 - Blarge)
    (rep : ∀ z ∈ old, z = ρ (P N) ∨ PureRival ρ P N Bsmall Blarge z) :
    old.card + (u - l - 1) ≤ pool.card := by
  apply count_layers C sub l u (by linarith)
  intro m hl hm i il iu pl pu mem
  have l₁ : (l : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
  have m₁ : (m : ℝ) + 1 ≤ u := by exact_mod_cast Nat.succ_le_of_lt hm
  have low : Bsmall < P i 0 := by linarith
  have high : P i 0 < x 0 - Blarge := by linarith
  have ine : i ≠ N := by
    intro eq
    rw [eq, C.finish] at high
    linarith
  rcases rep _ mem with endpt | rival
  · exact ine (C.inj i N il iu (il.trans iu) le_rfl endpt)
  · obtain ⟨H', ρ', h', x', y', q', t, P', d, b, eq, ht, pureWord,
      pos, finish, hlarge, ordered⟩ := rival
    obtain ⟨a, cls, fst, ord⟩ := ordered i il (lt_of_le_of_ne iu ine)
    refine mixed_pure d a b (Bsmall := Bsmall) ?_ ?_ hlarge ht pureWord pos ord (cls.trans eq.symm)
    · rw [fst]
      exact low
    · rw [fst, finish, C.finish]
      exact high

#print axioms swap_forces
#print axioms middle_layer
#print axioms mixed_pure
#print axioms first_crossing
#print axioms count_layers
#print axioms middle_count
#print axioms mixed_count

end T3
