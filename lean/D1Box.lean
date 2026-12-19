import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# The common coordinate box in D1

Pure finite-dimensional linear algebra. The dimension is taken in the span of
the input family. No hypotheses on toric ideals or regularity occur here.
-/

open Module Submodule
open scoped BigOperators

namespace D1Box

variable {ι κ : Type*} [Fintype ι]

/-- A finite family containing a basis contains a basis in whose coordinates
every member has all coefficients of absolute value at most one. -/
theorem maxDetBasis {M : Type*} [AddCommGroup M] [Module ℝ M] [Fintype κ]
    (v : ι → M) (e : Basis κ ℝ M) (a : κ → ι) (ha : v ∘ a = ⇑e) :
    ∃ p : κ → ι, LinearIndependent ℝ (v ∘ p) ∧
      ∀ i, ∃ x : κ → ℝ, (∀ k, |x k| ≤ 1) ∧ ∑ k, x k • v (p k) = v i := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (κ → ι))
    (fun q => |e.det (v ∘ q)|) ⟨a, Finset.mem_univ a⟩
  have hpos : 0 < |e.det (v ∘ p)| := by
    apply lt_of_lt_of_le _ (hp a (Finset.mem_univ a))
    simp [ha, e.det_self]
  obtain ⟨hli, hspan⟩ := (e.is_basis_iff_det (v := v ∘ p)).mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let b := Basis.mk hli hspan.ge
  refine ⟨p, hli, fun i => ⟨fun k => b.repr (v i) k, ?_, ?_⟩⟩
  · intro k
    -- Replacing column k with v i is another admissible tuple.
    have hrep : e.det (v ∘ p) * b.repr (v i) k =
        e.det (Function.update (v ∘ p) k (v i)) := by
      exact DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hli hspan.ge k) (v i)
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_one, ← abs_mul, hrep, ← Function.comp_update]
    exact hp _ (Finset.mem_univ _)
  · have hbp : ⇑b = v ∘ p := Basis.coe_mk _ _
    simpa only [hbp, Function.comp_apply] using b.sum_repr (v i)

/-- Pointwise triangle inequality for a combination with bounded coefficients. -/
theorem abs_combination [Fintype κ] (x y : κ → ℝ) (hx : ∀ k, |x k| ≤ 1) :
    |∑ k, x k * y k| ≤ ∑ k, |y k| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hx k)

/-- A finite family of vectors of ℓ₁ norm at most 2D admits a common box of
total half-width at most 2rD, with r the actual dimension of its span.
This includes empty families, zero vectors and zero-dimensional spaces. -/
theorem commonBox {n : ℕ} (v : ι → Fin n → ℝ) (D : ℝ)
    (hD : ∀ i, ∑ j, |v i j| ≤ 2 * D) :
    ∃ B : Fin n → ℝ, (∀ j, 0 ≤ B j) ∧ (∀ i j, |v i j| ≤ B j) ∧
      ∑ j, B j ≤ 2 * (finrank ℝ (span ℝ (Set.range v)) : ℝ) * D := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let _ : Fintype κ := Fintype.ofInjective a ha
  let S := span ℝ (Set.range (v ∘ a))
  have hmem (i : ι) : v i ∈ S := by
    unfold S
    rw [hspan]
    exact subset_span (Set.mem_range_self i)
  let w : ι → S := fun i => ⟨v i, hmem i⟩
  have hw : w ∘ a = ⇑(Basis.span hli) := by
    funext k
    apply Subtype.ext
    exact (Basis.coe_span_apply hli k).symm
  obtain ⟨p, _, hp⟩ := maxDetBasis w (Basis.span hli) a hw
  refine ⟨fun j => ∑ k, |v (p k) j|, fun j => Finset.sum_nonneg
    (fun k _ => abs_nonneg _), ?_, ?_⟩
  · intro i j
    obtain ⟨x, hx, hrepr⟩ := hp i
    have hv : ∑ k, x k • v (p k) = v i := by
      have h := congrArg S.subtype hrepr
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    rw [← hv, Finset.sum_apply]
    exact abs_combination x (fun k => v (p k) j) hx
  · rw [Finset.sum_comm, ← hspan, finrank_span_eq_card hli]
    calc
      _ ≤ ∑ _k : κ, 2 * D := Finset.sum_le_sum fun k _ => hD (p k)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- A known upper bound on the dimension suffices. In particular one may
take D = c e for a family already known to have ℓ₁ norm at most 2 c e. -/
theorem commonBox_of_rank_le {n c : ℕ} (v : ι → Fin n → ℝ) (D : ℝ)
    (hD₀ : 0 ≤ D) (hD : ∀ i, ∑ j, |v i j| ≤ 2 * D)
    (hr : finrank ℝ (span ℝ (Set.range v)) ≤ c) :
    ∃ B : Fin n → ℝ, (∀ j, 0 ≤ B j) ∧ (∀ i j, |v i j| ≤ B j) ∧
      ∑ j, B j ≤ 2 * (c : ℝ) * D := by
  obtain ⟨B, hB, hbound, hsum⟩ := commonBox v D hD
  exact ⟨B, hB, hbound, hsum.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) zero_le_two) hD₀)⟩

/-- The D1 estimate when the inputs are circuits. The same box works
simultaneously for every combination of at most c inputs with coefficients
of absolute value at most one, including repeated inputs. Applying it to
primitive relations requires the conformal decomposition from D1. -/
theorem cubicBox {n c : ℕ} (v : ι → Fin n → ℝ) (e : ℝ)
    (he : 0 ≤ e) (hv : ∀ i, ∑ j, |v i j| ≤ 2 * e)
    (hr : finrank ℝ (span ℝ (Set.range v)) ≤ c) :
    ∃ M : Fin n → ℝ, (∀ j, 0 ≤ M j) ∧
      (∀ t : ℕ, t ≤ c → ∀ (a : Fin t → ι) (x : Fin t → ℝ),
        (∀ k, |x k| ≤ 1) → ∀ j, |∑ k, x k * v (a k) j| ≤ M j) ∧
      ∑ j, M j ≤ 2 * (c : ℝ) ^ 2 * e := by
  obtain ⟨B, hB, hbound, hsum⟩ := commonBox_of_rank_le v e he hv hr
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  refine ⟨fun j => c * B j, fun j => mul_nonneg hc (hB j), ?_, ?_⟩
  · intro t ht a x hx j
    calc
      _ ≤ ∑ k, |v (a k) j| := abs_combination x (fun k => v (a k) j) hx
      _ ≤ ∑ _k : Fin t, B j := Finset.sum_le_sum fun k _ => hbound (a k) j
      _ = (t : ℝ) * B j := by rw [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (hB j)
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum hc).trans_eq (by ring)

#print axioms maxDetBasis
#print axioms abs_combination
#print axioms commonBox
#print axioms commonBox_of_rank_le
#print axioms cubicBox

end D1Box
