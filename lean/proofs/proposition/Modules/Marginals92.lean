import Target

namespace Marginals
open Matrix Finset
open scoped ComplexOrder
noncomputable section
abbrev S := Fin 2
abbrev V := S × S
abbrev LocalOp := Matrix S S ℂ
abbrev Joint := Matrix V V ℂ

def positive {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) : Prop :=
  R.IsHermitian ∧ ∀ v : ι → ℂ, 0 ≤ (∑ i, ∑ j, star (v i) * R i j * v j).re

def density {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) : Prop :=
  positive R ∧ R.trace = 1

theorem psd_iff {ι : Type} [Fintype ι] (R : Matrix ι ι ℂ) :
    positive R ↔ R.PosSemidef := by
  have aux (v : ι → ℂ) :
      (∑ i, ∑ j, star (v i) * R i j * v j) = star v ⬝ᵥ R *ᵥ v := by
    simp only [dotProduct, mulVec, Pi.star_apply, mul_sum, mul_assoc]
  rw [posSemidef_iff_dotProduct_mulVec]
  unfold positive
  simp_rw [aux, Complex.nonneg_iff]
  constructor
  · rintro ⟨h,hv⟩
    refine ⟨h, fun v => ⟨hv v, ?_⟩⟩
    have hh := congrArg Complex.im (h.star_dotProduct_mulVec_comm v v)
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  · exact fun ⟨h,hv⟩ => ⟨h,fun v => (hv v).1⟩

def α : LocalOp := diagonal fun i => if i = 0 then 1 else 0
def β : LocalOp := diagonal fun _ => 1/2
def rho : Joint := diagonal fun i => if i.1 = 0 then 1/2 else 0

theorem density_α : density α := by
  refine ⟨(psd_iff _).mpr (PosSemidef.diagonal ?_), ?_⟩
  · intro i; simp only [Pi.zero_apply]; split <;> norm_num
  · norm_num [α, trace, Fin.sum_univ_two]

theorem density_β : density β := by
  refine ⟨(psd_iff _).mpr (PosSemidef.diagonal ?_), ?_⟩
  · intro i; norm_num [Complex.nonneg_iff]
  · norm_num [β, trace, Fin.sum_univ_two]

theorem density_rho : density rho := by
  refine ⟨(psd_iff _).mpr (PosSemidef.diagonal ?_), ?_⟩
  · intro i; simp only [Pi.zero_apply]; split <;> norm_num [Complex.nonneg_iff]
  · norm_num [rho, trace, Fintype.sum_prod_type, Fin.sum_univ_two]

def fstMarg (R : Joint) : LocalOp := fun i k => ∑ j, R (i,j) (k,j)
def sndMarg (R : Joint) : LocalOp := fun j l => ∑ i, R (i,j) (i,l)

theorem rho_fst : fstMarg rho = α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fstMarg,rho,α,Fin.sum_univ_two,diagonal_apply]

theorem rho_snd : sndMarg rho = β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sndMarg,rho,β,Fin.sum_univ_two,diagonal_apply]

theorem zero_col {R : Joint} (h : R.PosSemidef) (ha : fstMarg R = α) (j : S)
    (u : V) : R u (1,j) = 0 := by
  have eq : (∑ l, R (1,l) (1,l)) = 0 := by
    change fstMarg R 1 1 = _
    rw [ha]
    simp [α]
  have dz : R (1,j) (1,j) = 0 :=
    le_antisymm ((single_le_sum (f := fun l => R (1,l) (1,l))
      (fun _ _ => h.diag_nonneg) (mem_univ j)).trans_eq eq) h.diag_nonneg
  let x : V → ℂ := Pi.single (1,j) 1
  have st : star x = x := by ext i; simp [x, Pi.single_apply]
  have hz : R *ᵥ x = 0 := h.dotProduct_mulVec_zero_iff.mp (by
    rw [st]
    simp [x, single_dotProduct, dz])
  simpa [x, mulVec_single_one] using congrFun hz u

theorem unique {R : Joint} (h : density R) (ha : fstMarg R = α)
    (hb : sndMarg R = β) : R = rho := by
  have hp := (psd_iff R).mp h.1
  have z := zero_col hp ha
  have row (j : S) (u : V) : R (1,j) u = 0 := by
    rw [← hp.isHermitian.eq, conjTranspose_apply, z, star_zero]
  ext ⟨i,j⟩ ⟨k,l⟩
  have a : R (0,j) (0,l) = β j l := by
    rw [← hb]
    simp [sndMarg,Fin.sum_univ_two,z]
  fin_cases i <;> fin_cases k <;> simp [a,z,row,rho,β,diagonal_apply]

end
end Marginals

namespace Marginals
open Matrix Filter Topology
noncomputable section

def prodFilter (A B : LocalOp) : Joint :=
  fun x y => A x.1 y.1 * B x.2 y.2

def result (A B : LocalOp) := prodFilter A B * rho * (prodFilter A B)ᴴ

theorem diag_result (A B : LocalOp) (i j : S) :
    result A B (i,j) (i,j) =
      (A i 0 * star (A i 0)) *
        (B j 0 * star (B j 0) + B j 1 * star (B j 1)) / 2 := by
  simp only [result, rho, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, prodFilter, star_mul]
  norm_num
  ring

theorem rectangle (A B : LocalOp) (p : ℂ) :
    result A B (0,0) (0,0) / p * (result A B (1,1) (1,1) / p) =
    result A B (0,1) (0,1) / p * (result A B (1,0) (1,0) / p) := by
  simp only [diag_result]
  ring

theorem impossible (A B : ℕ → LocalOp) (p : ℕ → ℂ)
    (h : ∀ i j : S, Tendsto (fun n => result (A n) (B n) (i,j) (i,j) / p n)
       atTop (𝓝 (if i = j then (1 : ℂ)/2 else 0))) : False := by
  have h1 := (h 0 0).mul (h 1 1)
  have h2 := (h 0 1).mul (h 1 0)
  simp_rw [rectangle] at h1
  have he := tendsto_nhds_unique h1 h2
  norm_num at he

end
end Marginals
