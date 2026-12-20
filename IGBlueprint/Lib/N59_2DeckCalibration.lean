import IGBlueprint.Lib.N59_2BoundaryActual
import IGBlueprint.Lib.N59_2DeckSphere
import IGBlueprint.Lib.N61_1F

set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace IGBlueprint.Lib.N59_2

theorem coverShift_continuous (n : ℤ) : Continuous (coverShift n) := by
  simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using
    reciprocal_shift_continuous (fullTurn*(n:ℝ))

theorem coverShift_add (m n : ℤ) :
    coverShift m ∘ coverShift n=coverShift (m+n) := by
  have h := reciprocal_shift_comp (fullTurn*(m:ℝ)) (fullTurn*(n:ℝ))
  have he : fullTurn*(m:ℝ)+fullTurn*(n:ℝ)=fullTurn*((m+n:ℤ):ℝ) := by push_cast; ring
  rw [he] at h
  simpa only [coverShift,Complex.ofReal_mul,Complex.ofReal_intCast] using h

theorem coverShift_map_add (A : Curve) (m n : ℤ) :
    (A.map (coverShift n)).map (coverShift m)=A.map (coverShift (m+n)) := by
  rw [N61_1.map_comp_curve (coverShift_continuous n) (coverShift_continuous m),coverShift_add]

theorem period_pos_of_flowing {k : ℝ} (hk : flowing k) : 0<period k := by
  have hs : 0<Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsk := Real.sq_sqrt hk.1.le
  have hc : 0<chi k := by
    change 0<2/Real.sqrt k-Real.sqrt k/2
    apply sub_pos.2
    apply (lt_div_iff₀ hs).2
    nlinarith [hk.2]
  exact mul_pos (by positivity : 0<2*Real.pi) hc

/-- Once literal transport holds for every deck translate, its integer
calibration is unique by uniqueness of the two boundary readings. -/
theorem calibrated_indices_unique {k φ : ℝ} {u : ℂ} {h : HField} {A : Curve}
    (hk : flowing k)
    (hshift : ∀ m n : ℤ, ∀ b, (A.map (coverShift m)).coverRead k u h b →
      ((A.map (coverShift m)).map (coverShift n)).coverRead k u h (fun s => b s-n*period k)) :
    {n : ℤ | (A.map (coverShift n)).calibratedAt k φ u h}.Subsingleton := by
  intro m hm n hn
  have h := hshift m (n-m) (flankHeights k φ) hm
  rw [coverShift_map_add,sub_add_cancel] at h
  have he := readsAtTip_unique hn h
  have hside := congrFun he Side.left
  have hzero : ((n-m:ℤ):ℝ)*period k=0 := by linarith
  have hmn : ((n-m:ℤ):ℝ)=0 := (mul_eq_zero.1 hzero).resolve_right (period_pos_of_flowing hk).ne'
  have hsub : n-m=0 := by exact_mod_cast hmn
  omega

end IGBlueprint.Lib.N59_2
