import IGBlueprint.Lib.N25_6CoincidentBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- The positive angular derivative at every point of a protected
real launch interval follows by recentering the same reflected
univalent disk access. -/
theorem disk_angular_derivative {G : ℂ→ℂ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (ball 0 r))
    (hreal : ∀ z∈ball 0 r,z.im=0→‖G z‖=1)
    (hm : MapsTo G (ball 0 r∩H) (ball 0 1))
    (hi : InjOn G (ball 0 r∩H))
    {t : ℝ} (ht : t∈Ioo (-r) r) :
    ∃ d : ℝ,0<d∧deriv G t=(d:ℂ)*I*G t := by
  let ρ:=r-|t|
  have hρ : 0<ρ:=sub_pos.2 (abs_lt.2 ht)
  let K (z:ℂ):=G ((t:ℂ)+z)
  have hsub : MapsTo (fun z:ℂ=>(t:ℂ)+z) (ball 0 ρ) (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff]
    have hz':=mem_ball_zero_iff.1 hz
    exact (norm_add_le _ _).trans_lt (by rw [norm_real,Real.norm_eq_abs];dsimp [ρ] at hz';linarith)
  have hH : MapsTo (fun z:ℂ=>(t:ℂ)+z) (ball 0 ρ∩H) (ball 0 r∩H) :=
    fun z hz=>⟨hsub hz.1,by show 0 < ((t:ℂ)+z).im; rw [Complex.add_im,ofReal_im,zero_add]; exact hz.2⟩
  have hK : DifferentiableOn ℂ K (ball 0 ρ) :=
    hG.comp ((differentiableOn_const (t:ℂ)).add differentiableOn_id) hsub
  obtain ⟨d,hd,hder⟩:=disk_angular_derivative_at_zero hρ hK
    (fun z hz hzr=>hreal _ (hsub hz) (by simp [Complex.add_im,hzr]))
    (hm.comp hH) (fun z hz w hw he=>add_left_cancel (hi (hH hz) (hH hw) he))
  have htB : (t:ℂ)∈ball 0 r:=by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact ht
  have hderK : deriv K 0=deriv G t := by
    have hin : HasDerivAt (fun z : ℂ => (t:ℂ)+z) 1 0 := (hasDerivAt_id (0:ℂ)).const_add (t:ℂ)
    have hout : HasDerivAt G (deriv G t) ((fun z : ℂ => (t:ℂ)+z) 0) := by
      simpa using (hG.differentiableAt (isOpen_ball.mem_nhds htB)).hasDerivAt
    have h := hout.comp (0:ℂ) hin
    have h2 := h.deriv
    rw [mul_one] at h2
    exact h2
  rw [hderK] at hder
  exact ⟨d,hd,by simpa [K] using hder⟩

end IGBlueprint.Lib.N25_6
