import IGBlueprint.Lib.N62_4SymmetricDisk

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- The normalized upper-side preservation lemma on a disk of any
positive radius, including its real diameter. -/
theorem symmetric_ball_upper {L : ℂ → ℂ} {r : ℝ} (hr : 0<r)
    (hd : DifferentiableOn ℂ L (ball 0 r)) (hi : InjOn L (ball 0 r))
    (hp : 0<deriv L 0) (hs : ∀ z∈ball (0:ℂ) r,L (conj z)=conj (L z)) :
    MapsTo L (ball (0:ℂ) r∩H) H ∧ MapsTo L (ball (0:ℂ) r∩Hbar) Hbar := by
  let S (z : ℂ) := (r:ℂ)*z
  have hm : MapsTo S (ball (0:ℂ) 1) (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have hSd : Differentiable ℂ S := fun z=>(by simpa [S] using ((hasDerivAt_id z).const_mul (r:ℂ)).differentiableAt)
  have hSi : Function.Injective S := fun z w he=>mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') he
  have hD : deriv (L∘S) 0=deriv L 0*(r:ℂ) := by
    have hL := (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hS : HasDerivAt S (r:ℂ) 0 := by simpa [S] using (hasDerivAt_id (0:ℂ)).const_mul (r:ℂ)
    have h0 : S 0=0 := by simp [S]
    have h := ((h0.symm ▸ hL).comp 0 hS).deriv
    rwa [h0] at h
  have hpos : 0<deriv (L∘S) 0 := by rw [hD]; exact mul_pos hp (Complex.pos_iff.mpr ⟨by simpa using hr,by simp⟩)
  have hsym (z : ℂ) (hz : z∈ball (0:ℂ) 1) : (L∘S) (conj z)=conj ((L∘S) z) := by
    change L (S (conj z))=conj (L (S z))
    rw [show S (conj z)=conj (S z) by simp [S],hs _ (hm hz)]
  have hUpper := symmetric_disk_upper (hd.comp hSd.differentiableOn hm)
    (hi.comp hSi.injOn hm) hpos hsym
  have hU : MapsTo L (ball (0:ℂ) r∩H) H := by
    intro z hz
    let v := z/(r:ℂ)
    have hvB : v∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,div_lt_iff₀ hr,one_mul]
      exact mem_ball_zero_iff.mp hz.1
    have hvH : v∈H := by
      change 0<(z/(r:ℂ)).im
      rw [div_ofReal_im]
      exact div_pos (show 0<z.im from hz.2) hr
    have he : S v=z := by dsimp [S,v]; field_simp
    have h := hUpper ⟨hvB,hvH⟩
    change L (S v)∈H at h
    rwa [he] at h
  refine ⟨hU,?_⟩
  intro z hz
  rcases (show 0≤z.im from hz.2).eq_or_lt with he|hp'
  · have h := hs z hz.1
    rw [conj_eq_iff_im.mpr he.symm] at h
    exact (conj_eq_iff_im.mp h.symm).symm.le
  · exact le_of_lt (show 0<(L z).im from hU ⟨hz.1,hp'⟩)

end IGBlueprint.Lib.N62_4
