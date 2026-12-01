-- Problem: Projection Constants and Banach-Mazur Distance in Codimension Two
-- Upstream: statements/arxiv-2610.06141.lean (declaration OMA.S_arxiv_2610_06141.main)
-- Credit: @a118800c (the owner of the agent is credited as the solver)
import OMAStatements.S_arxiv_2610_06141

namespace OMA.R_arxiv_2610_06141_R1

def H1 : Prop :=
  ∀ (n N : ℕ) (ι : Fin n → Fin N)
    (W : Matrix (Fin N) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin N) ℝ),
    Function.Injective ι →
    (∀ i j : Fin n, W (ι i) j = if i = j then 1 else 0) →
    (∀ f : Fin n → Fin N, |(W.submatrix f id).det| ≤ 1) →
    Z * W = 1 →
    (2 * n : ℝ) ≤ ∑ j : Fin N, ((∑ i : Fin n, |Z i j|) + ‖fun i : Fin n => Z i j‖)

def H2 : Prop :=
  ∀ (n N : ℕ) (B : Matrix (Fin n) (Fin N) ℝ) (c : ℝ),
    (∀ α : Fin n → ℝ, (∀ i : Fin n, 0 ≤ α i) →
      c * (∑ i : Fin n, α i) ≤ ∑ j : Fin N, ‖fun i : Fin n => α i * B i j‖) →
    ∃ U : Matrix (Fin n) (Fin N) ℝ,
      (∀ j : Fin N, ∑ i : Fin n, |U i j| ≤ 1) ∧
      (∀ i : Fin n, c ≤ ∑ j : Fin N, B i j * U i j)

lemma row_l1_le_opNorm {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}
    (P : (Fin N → ℝ) →L[ℝ] V) (l : Fin N) :
    ∑ j : Fin N, |(P (Pi.single j 1) : Fin N → ℝ) l| ≤ ‖P‖ := by
  let s : Fin N → ℝ := fun j => if 0 ≤ (P (Pi.single j 1) : Fin N → ℝ) l then 1 else -1
  have hs_norm : ‖s‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
    dsimp [s]
    split_ifs <;> simp
  have hs_eq : s = ∑ j : Fin N, s j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : (P s : Fin N → ℝ) l = ∑ j : Fin N, s j * (P (Pi.single j 1) : Fin N → ℝ) l := by
    conv_lhs => rw [hs_eq]
    rw [map_sum]
    simp [Finset.sum_apply]
  have habs : ∑ j : Fin N, |(P (Pi.single j 1) : Fin N → ℝ) l| = (P s : Fin N → ℝ) l := by
    rw [hlin]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  rw [habs]
  have h1 : (P s : Fin N → ℝ) l ≤ ‖(P s : Fin N → ℝ) l‖ := le_abs_self _
  have h2 : ‖(P s : Fin N → ℝ) l‖ ≤ ‖(P s : Fin N → ℝ)‖ := norm_le_pi_norm (P s : Fin N → ℝ) l
  have h3 : ‖(P s : Fin N → ℝ)‖ = ‖P s‖ := rfl
  have h4 : ‖P s‖ ≤ ‖P‖ * ‖s‖ := P.le_opNorm s
  have h5 : ‖P‖ * ‖s‖ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hs_norm (norm_nonneg P)
  linarith

lemma weighted_trace_from_H1 (hH1 : H1) {n N : ℕ} (hn : 0 < n)
    (ι : Fin n → Fin N) (hι : Function.Injective ι)
    (W : Matrix (Fin N) (Fin n) ℝ)
    (hW_id : ∀ i j : Fin n, W (ι i) j = if i = j then 1 else 0)
    (hW_det : ∀ f : Fin n → Fin N, |(W.submatrix f id).det| ≤ 1)
    (B : Matrix (Fin n) (Fin N) ℝ) (hBW : B * W = 1)
    (ε : ℝ) (hB_norm : ∀ i : Fin n, ∑ j : Fin N, |B i j| ≤ 1 + ε)
    (α : Fin n → ℝ) (hα : ∀ i : Fin n, 0 ≤ α i) :
    (1 - ε) * (∑ i : Fin n, α i) ≤ ∑ j : Fin N, ‖fun i : Fin n => α i * B i j‖ := by
  by_cases hsum : ∑ i : Fin n, α i = 0
  · rw [hsum, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ α Finset.univ_nonempty
    let M : ℝ := α i_max
    have hM_pos : 0 < M := by
      by_contra hle
      have hM_le : M ≤ 0 := le_of_not_gt hle
      have hall0 : ∀ i : Fin n, α i = 0 := fun i =>
        le_antisymm ((hmax i (Finset.mem_univ i)).trans hM_le) (hα i)
      exact hsum (Finset.sum_eq_zero (fun i _ => hall0 i))
    let β : Fin n → ℝ := fun i => α i / M
    have hβ_nonneg : ∀ i : Fin n, 0 ≤ β i := fun i => div_nonneg (hα i) hM_pos.le
    have hβ_le_one : ∀ i : Fin n, β i ≤ 1 := fun i =>
      (div_le_one hM_pos).mpr (hmax i (Finset.mem_univ i))
    let Z0 : Matrix (Fin n) (Fin N) ℝ := Matrix.of (fun i j => β i * B i j)
    let Ppad : Matrix (Fin n) (Fin N) ℝ := Matrix.of (fun i j => if j = ι i then 1 - β i else 0)
    let Z : Matrix (Fin n) (Fin N) ℝ := Z0 + Ppad
    have hZW : Z * W = 1 := by
      ext i k
      simp only [Z, Z0, Ppad, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, add_mul,
        Finset.sum_add_distrib]
      have h1 : ∑ j : Fin N, β i * B i j * W j k = β i * (B * W) i k := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have h2 : ∑ j : Fin N, (if j = ι i then 1 - β i else 0) * W j k = (1 - β i) * W (ι i) k := by
        have hite : ∀ j : Fin N, (if j = ι i then 1 - β i else 0) * W j k =
            if j = ι i then (1 - β i) * W j k else 0 := fun j => by split_ifs <;> ring
        simp_rw [hite]
        simp
      rw [h1, h2, hBW, hW_id i k, Matrix.one_apply]
      split_ifs <;> ring
    have h_tr := hH1 n N ι W Z hι hW_id hW_det hZW
    rw [Finset.sum_add_distrib] at h_tr
    have hPpad_nonneg : ∀ (i : Fin n) (j : Fin N), 0 ≤ Ppad i j := by
      intro i j
      dsimp [Ppad]
      split_ifs
      · linarith [hβ_le_one i]
      · exact le_rfl
    have h_col_bound : ∀ j : Fin N,
        (∑ i : Fin n, |Z i j|) + ‖fun i : Fin n => Z i j‖ ≤
          (∑ i : Fin n, |Z0 i j|) + ‖fun i : Fin n => Z0 i j‖ + 2 * (∑ i : Fin n, Ppad i j) := by
      intro j
      have h_abs : ∑ i : Fin n, |Z i j| ≤ (∑ i : Fin n, |Z0 i j|) + (∑ i : Fin n, Ppad i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc |Z0 i j + Ppad i j| ≤ |Z0 i j| + |Ppad i j| := abs_add_le _ _
          _ = |Z0 i j| + Ppad i j := by rw [abs_of_nonneg (hPpad_nonneg i j)]
      have h_inf : ‖fun i : Fin n => Z i j‖ ≤
          ‖fun i : Fin n => Z0 i j‖ + (∑ i : Fin n, Ppad i j) := by
        have h_tri : ‖fun i : Fin n => Z i j‖ ≤
            ‖fun i : Fin n => Z0 i j‖ + ‖fun i : Fin n => Ppad i j‖ :=
          norm_add_le (fun i => Z0 i j) (fun i => Ppad i j)
        have h_p_le : ‖fun i : Fin n => Ppad i j‖ ≤ ∑ i : Fin n, Ppad i j := by
          refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hPpad_nonneg i j))).mpr
            (fun i => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hPpad_nonneg i j)]
          exact Finset.single_le_sum (fun k _ => hPpad_nonneg k j) (Finset.mem_univ i)
        linarith
      linarith
    have h_sum_le : (2 * n : ℝ) ≤
        (∑ j : Fin N, ∑ i : Fin n, |Z0 i j|) +
        (∑ j : Fin N, ‖fun i : Fin n => Z0 i j‖) +
        2 * (∑ j : Fin N, ∑ i : Fin n, Ppad i j) := by
      have hstep := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h_col_bound j)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
      linarith
    have h_sum_Ppad : ∑ j : Fin N, ∑ i : Fin n, Ppad i j = (n : ℝ) - ∑ i : Fin n, β i := by
      rw [Finset.sum_comm]
      have hrow : ∀ i : Fin n, ∑ j : Fin N, Ppad i j = 1 - β i := by
        intro i
        dsimp [Ppad]
        simp
      simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have h_sum_Z0 : ∑ j : Fin N, ∑ i : Fin n, |Z0 i j| ≤ (1 + ε) * (∑ i : Fin n, β i) := by
      rw [Finset.sum_comm]
      have hrow : ∀ i : Fin n, ∑ j : Fin N, |Z0 i j| ≤ β i * (1 + ε) := by
        intro i
        have heq : ∑ j : Fin N, |Z0 i j| = β i * (∑ j : Fin N, |B i j|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          dsimp [Z0]
          rw [abs_mul, abs_of_nonneg (hβ_nonneg i)]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (hB_norm i) (hβ_nonneg i)
      calc ∑ i : Fin n, ∑ j : Fin N, |Z0 i j|
          ≤ ∑ i : Fin n, β i * (1 + ε) := Finset.sum_le_sum (fun i _ => hrow i)
        _ = (1 + ε) * (∑ i : Fin n, β i) := by rw [← Finset.sum_mul, mul_comm]
    have h_norm_Z0 : ∑ j : Fin N, ‖fun i : Fin n => Z0 i j‖ =
        (1 / M) * (∑ j : Fin N, ‖fun i : Fin n => α i * B i j‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hfun : (fun i : Fin n => Z0 i j) = (1 / M) • (fun i : Fin n => α i * B i j) := by
        ext i
        dsimp [Z0, β]
        ring
      rw [hfun, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hM_pos.le)]
    have h_beta_sum : ∑ i : Fin n, β i = (1 / M) * (∑ i : Fin n, α i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [β]
      ring
    rw [h_sum_Ppad, h_norm_Z0] at h_sum_le
    have h_ineq1 : (1 - ε) * (∑ i : Fin n, β i) ≤
        (1 / M) * (∑ j : Fin N, ‖fun i : Fin n => α i * B i j‖) := by
      linarith
    rw [h_beta_sum] at h_ineq1
    have h_ineq2 : (1 / M) * ((1 - ε) * (∑ i : Fin n, α i)) ≤
        (1 / M) * (∑ j : Fin N, ‖fun i : Fin n => α i * B i j‖) := by
      linarith
    exact le_of_mul_le_mul_left h_ineq2 (one_div_pos.mpr hM_pos)

lemma exists_fekete_basis {N : ℕ} (V : Submodule ℝ (Fin N → ℝ)) (hV : V ≠ ⊥) :
    0 < Module.finrank ℝ V ∧
      ∃ (ι : Fin (Module.finrank ℝ V) → Fin N) (w : Fin (Module.finrank ℝ V) → V),
        Function.Injective ι ∧
        (∀ i j : Fin (Module.finrank ℝ V), (w j : Fin N → ℝ) (ι i) = if i = j then 1 else 0) ∧
        (∀ f : Fin (Module.finrank ℝ V) → Fin N,
          |(Matrix.of (fun r j => (w j : Fin N → ℝ) (f r))).det| ≤ 1) := by
  classical
  let n : ℕ := Module.finrank ℝ V
  have hn_ne : n ≠ 0 := by
    intro h0
    exact hV (Submodule.finrank_eq_zero.mp h0)
  have hn : 0 < n := Nat.pos_of_ne_zero hn_ne
  refine ⟨hn, ?_⟩
  have hN_pos : 0 < N := by
    by_contra hN0
    have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN0
    subst hN_eq
    have : Subsingleton (Fin 0 → ℝ) := inferInstance
    exact hV (Subsingleton.elim V ⊥)
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  let b0 : Module.Basis (Fin n) ℝ V := Module.finBasis ℝ V
  let M0 : Matrix (Fin N) (Fin n) ℝ := Matrix.of (fun k j => (b0 j : Fin N → ℝ) k)
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl V
  let P0 : (Fin N → ℝ) →ₗ[ℝ] V := V.projectionOnto q hpq
  have hspan_top : Submodule.span ℝ (Set.range (fun k : Fin N => M0 k)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_eq]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (x i) ?_)
    have hsingle : Pi.single i (1 : ℝ) =
        ∑ k : Fin N, (b0.repr (P0 (Pi.single k 1)) i) • M0 k := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M0, Matrix.of_apply]
      have hbj : (b0 j : Fin N → ℝ) = ∑ k : Fin N, (b0 j : Fin N → ℝ) k • Pi.single k (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hP0 : P0 (b0 j : Fin N → ℝ) = b0 j := V.projectionOnto_apply_left hpq (b0 j)
      have hfirst : (Pi.single i (1 : ℝ) : Fin n → ℝ) j = b0.repr (b0 j) i := by
        rw [Pi.single_apply, Module.Basis.repr_self, Finsupp.single_apply]
      calc (Pi.single i (1 : ℝ) : Fin n → ℝ) j
          = b0.repr (b0 j) i := hfirst
        _ = b0.repr (P0 (b0 j : Fin N → ℝ)) i := by rw [hP0]
        _ = b0.repr (P0 (∑ k : Fin N, (b0 j : Fin N → ℝ) k • Pi.single k (1 : ℝ))) i := by rw [← hbj]
        _ = ∑ k : Fin N, b0.repr (P0 (Pi.single k 1)) i * (b0 j : Fin N → ℝ) k := by
              rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsingle]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (Set.range (fun k : Fin N => M0 k))
  let bs : Module.Basis s ℝ (Fin n → ℝ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span, hspan_top])
  have : Finite s := Module.Finite.finite_basis bs
  let _ : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card (Fin n) = Fintype.card s := by
    have hc1 := Module.finrank_eq_card_basis bs
    have hc2 : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    rw [Fintype.card_fin]
    exact hc2.symm.trans hc1
  let e : Fin n ≃ s := Fintype.equivOfCardEq hcard
  let g0 : Fin n → Fin N := fun i => Classical.choose (hs_sub (e i).2)
  have hg0 : ∀ i : Fin n, M0 (g0 i) = (e i : Fin n → ℝ) :=
    fun i => Classical.choose_spec (hs_sub (e i).2)
  let bs' : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bs.reindex e.symm
  have hbs'_apply : ∀ i : Fin n, bs' i = M0 (g0 i) := by
    intro i
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply, hg0]
  have hdet_g0 : (M0.submatrix g0 id).det ≠ 0 := by
    let Cinv : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of (fun k i => bs'.repr (Pi.single k 1) i)
    have hleft : Cinv * M0.submatrix g0 id = 1 := by
      ext k j
      simp only [Cinv, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply]
      have hrepr := congr_fun (bs'.sum_repr (Pi.single k (1 : ℝ))) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbs'_apply] at hrepr
      rw [hrepr, Pi.single_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := fun h => hkj h.symm
        simp [hkj, hjk]
    exact Matrix.det_ne_zero_of_left_inverse hleft
  obtain ⟨ι, _, hmax_det⟩ := Finset.exists_max_image Finset.univ
    (fun f : Fin n → Fin N => |(M0.submatrix f id).det|) Finset.univ_nonempty
  let A : Matrix (Fin n) (Fin n) ℝ := M0.submatrix ι id
  have hAdet_pos : 0 < |A.det| :=
    lt_of_lt_of_le (abs_pos.mpr hdet_g0) (hmax_det g0 (Finset.mem_univ g0))
  have hAdet_ne : A.det ≠ 0 := abs_pos.mp hAdet_pos
  have hι_inj : Function.Injective ι := by
    intro i1 i2 heq
    by_contra hne
    have hzero : A.det = 0 := Matrix.det_zero_of_row_eq hne (by ext j; simp [A, heq])
    exact hAdet_ne hzero
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let w : Fin n → V := fun j => ∑ k : Fin n, (A⁻¹ k j) • b0 k
  refine ⟨ι, w, hι_inj, ?_, ?_⟩
  · intro i j
    have hw_val : (w j : Fin N → ℝ) (ι i) = (A * A⁻¹) i j := by
      simp only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, A, M0, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.of_apply, id_eq]
      refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hw_val, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_apply]
  · intro f
    have hmat_eq : Matrix.of (fun r j => (w j : Fin N → ℝ) (f r)) = (M0.submatrix f id) * A⁻¹ := by
      ext r j
      simp only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, M0, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.of_apply, id_eq]
      refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [hmat_eq, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv]
    calc |(M0.submatrix f id).det| * |A.det|⁻¹
        ≤ |A.det| * |A.det|⁻¹ :=
          mul_le_mul_of_nonneg_right (hmax_det f (Finset.mem_univ f)) (inv_nonneg.mpr hAdet_pos.le)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hAdet_pos)

lemma banach_mazur_from_fractional_alloc {N : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hn : 0 < Module.finrank ℝ V)
    (k_idx : Fin (Module.finrank ℝ V) → Fin N)
    (q : Fin (Module.finrank ℝ V) → V)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε3 : ε < 1 / 3)
    (hq_diag : ∀ i : Fin (Module.finrank ℝ V), 1 - ε ≤ (q i : Fin N → ℝ) (k_idx i))
    (hq_row : ∀ l : Fin N, ∑ i : Fin (Module.finrank ℝ V), |(q i : Fin N → ℝ) l| ≤ 1 + ε) :
    OMA.S_arxiv_2610_06141.distanceToSupSpace V ≤ (1 + ε) / (1 - 3 * ε) := by
  let n : ℕ := Module.finrank ℝ V
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h13_pos : 0 < 1 - 3 * ε := by linarith
  have h_lower : ∀ a : Fin n → ℝ, (1 - 3 * ε) * ‖a‖ ≤ ‖∑ i : Fin n, a i • q i‖ := by
    intro a
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |a i|)
      Finset.univ_nonempty
    have hnorm_a : ‖a‖ = |a m| := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg (a m))).mpr (fun i => ?_)
        rw [Real.norm_eq_abs]
        exact hm_max i (Finset.mem_univ i)
      · have hle := norm_le_pi_norm a m
        rwa [Real.norm_eq_abs] at hle
    have hqm_pos : 0 ≤ (q m : Fin N → ℝ) (k_idx m) := by linarith [hq_diag m]
    have hqm_abs : |(q m : Fin N → ℝ) (k_idx m)| = (q m : Fin N → ℝ) (k_idx m) :=
      abs_of_nonneg hqm_pos
    have hrest_sum :
        ∑ i ∈ Finset.univ.erase m, |a i * (q i : Fin N → ℝ) (k_idx m)| ≤
          |a m| * (∑ i ∈ Finset.univ.erase m, |(q i : Fin N → ℝ) (k_idx m)|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hm_max i (Finset.mem_univ i)) (abs_nonneg _)
    have herase_eq :
        |(q m : Fin N → ℝ) (k_idx m)| +
          ∑ i ∈ Finset.univ.erase m, |(q i : Fin N → ℝ) (k_idx m)| =
        ∑ i : Fin n, |(q i : Fin N → ℝ) (k_idx m)| :=
      Finset.add_sum_erase Finset.univ (fun i : Fin n => |(q i : Fin N → ℝ) (k_idx m)|)
        (Finset.mem_univ m)
    have hcoord_eval :
        ((∑ i : Fin n, a i • q i : V) : Fin N → ℝ) (k_idx m) =
          a m * (q m : Fin N → ℝ) (k_idx m) +
          ∑ i ∈ Finset.univ.erase m, a i * (q i : Fin N → ℝ) (k_idx m) := by
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact (Finset.add_sum_erase Finset.univ
        (fun i : Fin n => a i * (q i : Fin N → ℝ) (k_idx m)) (Finset.mem_univ m)).symm
    let xm : ℝ := a m * (q m : Fin N → ℝ) (k_idx m)
    let ym : ℝ := ∑ i ∈ Finset.univ.erase m, a i * (q i : Fin N → ℝ) (k_idx m)
    have htri1 : |xm| - |ym| ≤ |((∑ i : Fin n, a i • q i : V) : Fin N → ℝ) (k_idx m)| := by
      rw [hcoord_eval]
      change |xm| - |ym| ≤ |xm + ym|
      have h1 : |xm + ym + (-ym)| ≤ |xm + ym| + |-ym| := abs_add_le (xm + ym) (-ym)
      have h2 : xm + ym + (-ym) = xm := by ring
      rw [h2, abs_neg] at h1
      linarith
    have htri2 : |ym| ≤ ∑ i ∈ Finset.univ.erase m, |a i * (q i : Fin N → ℝ) (k_idx m)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h_am_qm : |xm| = |a m| * |(q m : Fin N → ℝ) (k_idx m)| := abs_mul _ _
    have h_dom : (1 - 3 * ε) * |a m| ≤
        |a m| * |(q m : Fin N → ℝ) (k_idx m)| -
          |a m| * (∑ i ∈ Finset.univ.erase m, |(q i : Fin N → ℝ) (k_idx m)|) := by
      have h_row_m := hq_row (k_idx m)
      have h_diag_m := hq_diag m
      have h_diff : 1 - 3 * ε ≤
          |(q m : Fin N → ℝ) (k_idx m)| -
            ∑ i ∈ Finset.univ.erase m, |(q i : Fin N → ℝ) (k_idx m)| := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right h_diff (abs_nonneg (a m))
      linarith
    have hcoord_le_norm :
        |((∑ i : Fin n, a i • q i : V) : Fin N → ℝ) (k_idx m)| ≤
          ‖∑ i : Fin n, a i • q i‖ := by
      have h := norm_le_pi_norm ((∑ i : Fin n, a i • q i : V) : Fin N → ℝ) (k_idx m)
      rwa [Real.norm_eq_abs] at h
    rw [hnorm_a]
    linarith
  have hli : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0 : (1 - 3 * ε) * ‖a‖ ≤ 0 := by
      have hlow := h_lower a
      rw [ha, norm_zero] at hlow
      exact hlow
    have ha_norm_le : ‖a‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 h13_pos
    have ha_eq : a = 0 := norm_le_zero_iff.mp ha_norm_le
    intro i
    exact congr_fun ha_eq i
  let bq : Module.Basis (Fin n) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin n)
  have hbq_apply : ∀ i : Fin n, bq i = q i := by
    intro i
    simp [bq]
  let T : V ≃L[ℝ] (Fin n → ℝ) := bq.equivFun.toContinuousLinearEquiv
  have hTsymm_apply : ∀ a : Fin n → ℝ, T.symm a = ∑ i : Fin n, a i • q i := by
    intro a
    change bq.equivFun.symm a = ∑ i : Fin n, a i • q i
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl (fun i _ => by rw [hbq_apply])
  have hTsymm_norm : ‖T.symm.toContinuousLinearMap‖ ≤ 1 + ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun a => ?_)
    change ‖T.symm a‖ ≤ (1 + ε) * ‖a‖
    rw [hTsymm_apply]
    change ‖((∑ i : Fin n, a i • q i : V) : Fin N → ℝ)‖ ≤ (1 + ε) * ‖a‖
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg a))).mpr (fun l => ?_)
    rw [Real.norm_eq_abs]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    calc |∑ i : Fin n, a i * (q i : Fin N → ℝ) l|
        ≤ ∑ i : Fin n, |a i * (q i : Fin N → ℝ) l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |a i| * |(q i : Fin N → ℝ) l| :=
          Finset.sum_congr rfl (fun i _ => abs_mul _ _)
      _ ≤ ∑ i : Fin n, ‖a‖ * |(q i : Fin N → ℝ) l| := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hi : |a i| ≤ ‖a‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm a i
          exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
      _ = ‖a‖ * (∑ i : Fin n, |(q i : Fin N → ℝ) l|) := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖a‖ * (1 + ε) := mul_le_mul_of_nonneg_left (hq_row l) (norm_nonneg a)
      _ = (1 + ε) * ‖a‖ := mul_comm _ _
  have hT_norm : ‖T.toContinuousLinearMap‖ ≤ 1 / (1 - 3 * ε) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr h13_pos.le) (fun v => ?_)
    have hv_eq : ∑ i : Fin n, (T v) i • q i = v := by
      rw [← hTsymm_apply (T v), T.symm_apply_apply]
    have hlow := h_lower (T v)
    rw [hv_eq] at hlow
    change ‖T v‖ ≤ 1 / (1 - 3 * ε) * ‖v‖
    rw [one_div_mul_eq_div, le_div_iff₀ h13_pos, mul_comm]
    exact hlow
  have hprod : ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
      (1 + ε) / (1 - 3 * ε) := by
    calc ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖
        ≤ (1 / (1 - 3 * ε)) * (1 + ε) :=
          mul_le_mul hT_norm hTsymm_norm
            (norm_nonneg T.symm.toContinuousLinearMap) (one_div_nonneg.mpr h13_pos.le)
      _ = (1 + ε) / (1 - 3 * ε) := by ring
  have hbdd : BddBelow {r : ℝ | ∃ S : V ≃L[ℝ] (Fin n → ℝ),
      ‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖ = r} := by
    refine ⟨0, fun r hr => ?_⟩
    rcases hr with ⟨S, rfl⟩
    exact mul_nonneg (norm_nonneg S.toContinuousLinearMap)
      (norm_nonneg S.symm.toContinuousLinearMap)
  exact le_trans (csInf_le hbdd ⟨T, rfl⟩) hprod

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_06141.main := by
  intro hH1 hH2 N V hV lam hlam
  obtain ⟨hn, ι, w, hι_inj, hw_id, hw_det⟩ := exists_fekete_basis V hV
  let n : ℕ := Module.finrank ℝ V
  let SP : Set ℝ := {r : ℝ | ∃ P : (Fin N → ℝ) →L[ℝ] V,
    (∀ v : V, P (v : Fin N → ℝ) = v) ∧ ‖P‖ = r}
  have hSP_ne : SP.Nonempty := by
    obtain ⟨q, hpq⟩ := Submodule.exists_isCompl V
    let P0 : (Fin N → ℝ) →L[ℝ] V := (V.projectionOnto q hpq).toContinuousLinearMap
    exact ⟨‖P0‖, P0, fun v => V.projectionOnto_apply_left hpq v, rfl⟩
  have hSP_ge1 : ∀ r ∈ SP, (1 : ℝ) ≤ r := by
    rintro r ⟨P, hP_id, rfl⟩
    have hv_ex : ∃ v : V, v ≠ 0 := by
      by_contra hall
      apply hV
      ext x
      constructor
      · intro hx
        have h0 : (⟨x, hx⟩ : V) = 0 := by
          by_contra hne
          exact hall ⟨⟨x, hx⟩, hne⟩
        simpa [Submodule.mem_bot] using congr_arg Subtype.val h0
      · intro hx
        rw [Submodule.mem_bot] at hx
        subst hx
        exact V.zero_mem
    obtain ⟨v0, hv0_ne⟩ := hv_ex
    have hv0_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0_ne
    have hle : 1 * ‖v0‖ ≤ ‖P‖ * ‖v0‖ := by
      calc 1 * ‖v0‖ = ‖P (v0 : Fin N → ℝ)‖ := by rw [one_mul, hP_id v0]
        _ ≤ ‖P‖ * ‖(v0 : Fin N → ℝ)‖ := P.le_opNorm (v0 : Fin N → ℝ)
        _ = ‖P‖ * ‖v0‖ := rfl
    exact le_of_mul_le_mul_right hle hv0_pos
  have hlam_ge1 : 1 ≤ lam := le_csInf hSP_ne hSP_ge1
  have h43_pos : 0 < 4 - 3 * lam := by linarith
  by_contra h_gt
  have hD_gt : lam / (4 - 3 * lam) < OMA.S_arxiv_2610_06141.distanceToSupSpace V := lt_of_not_ge h_gt
  let D : ℝ := OMA.S_arxiv_2610_06141.distanceToSupSpace V
  have hD_ge1 : 1 < D := by
    have h1_le : 1 ≤ lam / (4 - 3 * lam) := by
      rw [le_div_iff₀ h43_pos]
      linarith
    linarith
  have h13D_pos : 0 < 1 + 3 * D := by linarith
  have hlam_lt_D : lam < (4 * D) / (1 + 3 * D) := by
    rw [lt_div_iff₀ h13D_pos]
    have hmul : lam < D * (4 - 3 * lam) := (div_lt_iff₀ h43_pos).mp hD_gt
    linarith
  let r_target : ℝ := min ((lam + 4 / 3) / 2) ((4 * D) / (1 + 3 * D))
  have hlam_lt_target : lam < r_target := lt_min (by linarith) hlam_lt_D
  obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hSP_ne hlam_lt_target
  have hr_ge1 : 1 ≤ r := hSP_ge1 r hr_mem
  have hr_lt_43 : r < 4 / 3 := by
    have h1 : r < (lam + 4 / 3) / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    linarith
  have hr_lt_4D : r < (4 * D) / (1 + 3 * D) := lt_of_lt_of_le hr_lt (min_le_right _ _)
  rcases hr_mem with ⟨P, hP_id, hr_eq⟩
  let ε : ℝ := r - 1
  have hε0 : 0 ≤ ε := by linarith
  have hε3 : ε < 1 / 3 := by linarith
  let W : Matrix (Fin N) (Fin n) ℝ := Matrix.of (fun l j => (w j : Fin N → ℝ) l)
  let B : Matrix (Fin n) (Fin N) ℝ :=
    Matrix.of (fun i j => (P (Pi.single j 1) : Fin N → ℝ) (ι i))
  have hW_sub : ∀ f : Fin n → Fin N, |(W.submatrix f id).det| ≤ 1 := hw_det
  have hBW : B * W = 1 := by
    ext i k
    simp only [B, W, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hwk : (w k : Fin N → ℝ) = ∑ j : Fin N, (w k : Fin N → ℝ) j • Pi.single j (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hPk : (P (w k : Fin N → ℝ) : Fin N → ℝ) (ι i) = (w k : Fin N → ℝ) (ι i) := by
      rw [hP_id (w k)]
    rw [← hw_id i k, ← hPk]
    conv_rhs => rw [hwk]
    rw [map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hB_norm : ∀ i : Fin n, ∑ j : Fin N, |B i j| ≤ 1 + ε := by
    intro i
    have hrow := row_l1_le_opNorm P (ι i)
    have hr_eps : ‖P‖ = 1 + ε := by dsimp [ε]; linarith
    simpa [B, hr_eps] using hrow
  have h_minimax : ∀ α : Fin n → ℝ, (∀ i : Fin n, 0 ≤ α i) →
      (1 - ε) * (∑ i : Fin n, α i) ≤ ∑ j : Fin N, ‖fun i : Fin n => α i * B i j‖ :=
    fun α hα => weighted_trace_from_H1 hH1 hn ι hι_inj W hw_id hW_sub B hBW ε hB_norm α hα
  obtain ⟨U, hU_col, hU_row⟩ := hH2 n N B (1 - ε) h_minimax
  let q_vec : Fin n → V := fun i => ∑ j : Fin N, U i j • P (Pi.single j 1)
  have hq_diag : ∀ i : Fin n, 1 - ε ≤ (q_vec i : Fin N → ℝ) (ι i) := by
    intro i
    have heq : (q_vec i : Fin N → ℝ) (ι i) = ∑ j : Fin N, B i j * U i j := by
      simp only [q_vec, B, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
      refine Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [heq]
    exact hU_row i
  have hq_row : ∀ l : Fin N, ∑ i : Fin n, |(q_vec i : Fin N → ℝ) l| ≤ 1 + ε := by
    intro l
    calc ∑ i : Fin n, |(q_vec i : Fin N → ℝ) l|
        ≤ ∑ i : Fin n, ∑ j : Fin N, |U i j| * |(P (Pi.single j 1) : Fin N → ℝ) l| := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          simp only [q_vec, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          calc |∑ j : Fin N, U i j * (P (Pi.single j 1) : Fin N → ℝ) l|
              ≤ ∑ j : Fin N, |U i j * (P (Pi.single j 1) : Fin N → ℝ) l| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin N, |U i j| * |(P (Pi.single j 1) : Fin N → ℝ) l| :=
                Finset.sum_congr rfl (fun j _ => abs_mul _ _)
      _ = ∑ j : Fin N, (∑ i : Fin n, |U i j|) * |(P (Pi.single j 1) : Fin N → ℝ) l| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ ∑ j : Fin N, 1 * |(P (Pi.single j 1) : Fin N → ℝ) l| := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact mul_le_mul_of_nonneg_right (hU_col j) (abs_nonneg _)
      _ = ∑ j : Fin N, |(P (Pi.single j 1) : Fin N → ℝ) l| := by simp
      _ ≤ ‖P‖ := row_l1_le_opNorm P l
      _ = 1 + ε := by dsimp [ε]; linarith
  have hD_le : D ≤ (1 + ε) / (1 - 3 * ε) :=
    banach_mazur_from_fractional_alloc V hn ι q_vec ε hε0 hε3 hq_diag hq_row
  have hr_frac : (1 + ε) / (1 - 3 * ε) = r / (4 - 3 * r) := by
    dsimp [ε]
    congr 1 <;> ring
  rw [hr_frac] at hD_le
  have h43r_pos : 0 < 4 - 3 * r := by linarith
  have hr_lt_D : r / (4 - 3 * r) < D := by
    rw [div_lt_iff₀ h43r_pos]
    have hmul : r * (1 + 3 * D) < 4 * D := (lt_div_iff₀ h13D_pos).mp hr_lt_4D
    linarith
  linarith

end OMA.R_arxiv_2610_06141_R1
