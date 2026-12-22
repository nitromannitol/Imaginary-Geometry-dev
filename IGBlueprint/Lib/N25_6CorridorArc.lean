import IGBlueprint.Lib.N5_4CorridorGeometry
import IGBlueprint.Lib.N30_1Arc

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open InteractingSLE.WangWu (jordanIn)
open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
namespace IGBlueprint.Lib.N5_4
open IGBlueprint.Lib.N30_1Arc

/-- A thin embedded disk lies in the prescribed neighborhood and touches
the original boundary only near the two diameter ends. -/
theorem exists_buffered_disk_with_diameter {F : ℂ → ℂ} {V O O₀ O₁ : Set ℂ}
    (hc : ContinuousOn F (closedBall 0 1)) (hi : InjOn F (closedBall 0 1))
    (hV : F '' ball 0 1 = V) (hVo : IsOpen V)
    (hO : IsOpen O) (hdiam : F '' (Complex.ofReal '' Icc (-1) 1) ⊆ O)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (h₀ : F (-1) ∈ O₀) (h₁ : F 1 ∈ O₁) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g (-1) = F (-1) ∧ g 1 = F 1 ∧ g '' closedBall 0 1 ⊆ O ∧
      IsOpen (g '' ball 0 1) ∧ g '' ball 0 1 ⊆ V ∧
      (g '' closedBall 0 1) ∩ (F '' sphere 0 1) ⊆ O₀ ∪ O₁ ∧
      (∀ x ∈ ({-1,1} : Set ℂ), ∃ δ > 0, ball (F x) δ ∩ V ⊆ g '' ball 0 1) ∧
      g '' ball 0 1 = jordanIn (g '' sphere 0 1) ∧
      F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ g '' ball 0 1 := by
  let C := closedBall (0:ℂ) 1
  let I := Complex.ofReal '' Icc (-1:ℝ) 1
  have hIC : I ⊆ C := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact hx
  have hI : IsCompact I := isCompact_Icc.image Complex.continuous_ofReal
  have hFI := hI.image_of_continuousOn (hc.mono hIC)
  obtain ⟨η,hη,hηO⟩ := hFI.exists_cthickening_subset_open hO hdiam
  obtain ⟨d,hd,hdF⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hc) η hη
  let Bad := sphere (0:ℂ) 1 ∩ F ⁻¹' (O₀ ∪ O₁)ᶜ
  have hBad : IsCompact Bad := (isCompact_sphere _ _).of_isClosed_subset
    ((hc.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed isClosed_sphere
      (hO₀.union hO₁).isClosed_compl) inter_subset_left
  have hBad0 (z : ℂ) (hz : z ∈ Bad) : 0 < |z.im| := by
    refine abs_pos.2 fun him => ?_
    have hnorm := N30_1Arc.re_sq_add_im_sq hz.1
    rw [him,zero_pow (by decide : 2 ≠ 0),add_zero] at hnorm
    have hsq : (z.re-1)*(z.re+1) = 0 := by nlinarith
    rcases mul_eq_zero.1 hsq with he | he
    · have hz1 : z = 1 := Complex.ext (by change z.re = 1; linarith) (by simp [him])
      exact hz.2 (Or.inr (hz1.symm ▸ h₁))
    · have hz0 : z = -1 := Complex.ext (by change z.re = -1; linarith) (by simp [him])
      exact hz.2 (Or.inl (hz0.symm ▸ h₀))
  obtain ⟨b,hb,hbBad⟩ : ∃ b > 0, ∀ z ∈ Bad, b ≤ |z.im| := by
    by_cases hne : Bad.Nonempty
    · obtain ⟨z,hz,hmin⟩ := hBad.exists_isMinOn hne Complex.continuous_im.abs.continuousOn
      exact ⟨|z.im|,hBad0 z hz,fun w hw => hmin hw⟩
    · exact ⟨1,one_pos,fun z hz => False.elim (hne ⟨z,hz⟩)⟩
  let ε := min d b / 2
  have hε : 0 < ε := half_pos (lt_min hd hb)
  have hεd : ε < d := by dsimp [ε]; linarith [min_le_left d b]
  have hεb : ε < b := by dsimp [ε]; linarith [min_le_right d b]
  let S := stripHomeo ε hε
  let g := F ∘ S
  have hSC : MapsTo S C C := fun z hz => (stripHomeo_mem_closedBall hε hz).1
  have hSB : MapsTo S (ball 0 1) (ball 0 1) := fun z hz => stripHomeo_mem_ball hε hz
  have hgc : ContinuousOn g C := hc.comp S.continuous.continuousOn hSC
  have hgi : InjOn g C := fun z hz w hw he => S.injective (hi (hSC hz) (hSC hw) he)
  have htarget : g '' C ⊆ O := by
    rintro _ ⟨z,hz,rfl⟩
    have hs := stripHomeo_mem_closedBall hε hz
    let p : ℂ := ((S z).re : ℂ)
    have hp : p ∈ I := by
      refine ⟨(S z).re,?_ ,rfl⟩
      exact abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 hs.1))
    have hdist : dist (S z) p = |(S z).im| := by
      rw [dist_eq_norm]
      have he : S z - p = ((S z).im : ℂ)*Complex.I := by
        apply Complex.ext <;> simp [p,Complex.mul_re,Complex.mul_im]
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    have hdel := hdF _ hs.1 _ (hIC hp) (hdist ▸ hs.2.trans_lt hεd)
    exact hηO (mem_cthickening_of_dist_le _ _ η _ (mem_image_of_mem F hp) hdel.le)
  let U := S '' ball (0:ℂ) 1
  have hUo : IsOpen U := S.isOpenMap _ isOpen_ball
  have hUB : U ⊆ ball (0:ℂ) 1 := by rintro _ ⟨z,hz,rfl⟩; exact hSB hz
  have hUg : g '' ball (0:ℂ) 1 = V \ F '' (C \ U) := by
    rw [show g = F ∘ S from rfl,image_comp,← hV]
    change F '' U = F '' ball (0:ℂ) 1 \ F '' (C \ U)
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨mem_image_of_mem F (hUB hp),?_⟩
      rintro ⟨q,hq,he⟩
      exact hq.2 (hi hq.1 (ball_subset_closedBall (hUB hp)) he ▸ hp)
    · rintro ⟨⟨p,hp,rfl⟩,hn⟩
      refine ⟨p,?_ ,rfl⟩
      by_contra hnot
      exact hn ⟨p,⟨ball_subset_closedBall hp,hnot⟩,rfl⟩
  have hgo : IsOpen (g '' ball (0:ℂ) 1) := by
    rw [hUg]
    exact hVo.sdiff (((isCompact_closedBall (0:ℂ) 1).diff hUo).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have hgV : g '' ball (0:ℂ) 1 ⊆ V := hUg ▸ sdiff_subset
  have hcontact : (g '' C) ∩ (F '' sphere (0:ℂ) 1) ⊆ O₀ ∪ O₁ := by
    rintro _ ⟨⟨z,hz,rfl⟩,⟨p,hp,he⟩⟩
    have hs := stripHomeo_mem_closedBall hε hz
    have hp' : p = S z := hi (sphere_subset_closedBall hp) hs.1 he
    by_contra hn
    have hbad : S z ∈ Bad := ⟨hp' ▸ hp,hn⟩
    exact (hbBad _ hbad).not_gt (hs.2.trans_lt hεb)
  have hfix (x : ℂ) (hx : x ∈ ({-1,1} : Set ℂ)) : S x = x := by
    rcases hx with rfl | rfl
    · simpa using stripHomeo_real ε hε (-1)
    · exact stripHomeo_real ε hε 1
  have hcollar (x : ℂ) (hx : x ∈ ({-1,1} : Set ℂ)) :
      ∃ δ > 0, ball (F x) δ ∩ V ⊆ g '' ball 0 1 := by
    have hxC : x ∈ C := by rcases hx with rfl | rfl <;> simp [C]
    have hfixN : ∀ᶠ z in 𝓝 x, S z = z := by
      rcases hx with rfl | rfl
      · simpa using stripHomeo_eventually_eq hε (Or.inl rfl)
      · exact stripHomeo_eventually_eq hε (Or.inr rfl)
    obtain ⟨d',hd',hd'N⟩ := Metric.mem_nhds_iff.1 hfixN
    let K := C \ ball x d'
    have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
    have hFK := hK.image_of_continuousOn (hc.mono sdiff_subset)
    have hFx : F x ∉ F '' K := by
      rintro ⟨q,hq,he⟩
      exact hq.2 ((hi hq.1 hxC he) ▸ mem_ball_self hd')
    obtain ⟨δ,hδ,hδFK⟩ := Metric.isOpen_iff.1 hFK.isClosed.isOpen_compl _ hFx
    refine ⟨δ,hδ,?_⟩
    rintro y ⟨hy,hV'⟩
    rw [← hV] at hV'
    obtain ⟨p,hp,rfl⟩ := hV'
    have hpN : p ∈ ball x d' := by
      by_contra hn
      exact (hδFK hy) ⟨p,⟨ball_subset_closedBall hp,hn⟩,rfl⟩
    refine ⟨p,hp,?_⟩
    change F (S p) = F p
    rw [hd'N hpN]
  refine ⟨g,hgc,hgi,?_ ,?_ ,htarget,hgo,hgV,hcontact,hcollar,?_,?_⟩
  · change F (S (-1)) = F (-1)
    rw [hfix (-1) (by simp)]
  · change F (S 1) = F 1
    rw [hfix 1 (by simp)]
  · exact N30_1DiskEmbedding.image_disk_eq_jordanIn hgc hgi hgo
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have htB : (t:ℂ)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt];exact ht
    exact ⟨t,htB,by change F (S t)=F t;rw [stripHomeo_real ε hε t]⟩

/-- A planar crosscut with real endpoints admits a bounded embedded
Jordan corridor. Its real boundary contacts are restricted to the
given endpoint neighborhoods, and both endpoints have full collars. -/
theorem exists_crosscut_corridor_with_arc {w : ℝ → ℂ} {a b : ℝ} {O O₀ O₁ : Set ℂ}
    (hw : IsArcFrom w (a : ℂ) (b : ℂ)) (hab : a ≠ b)
    (hin : arcInt w ⊆ H) (hO : IsOpen O) (htube : arc w ⊆ O)
    (hO₀ : IsOpen O₀) (hO₁ : IsOpen O₁) (ha : (a : ℂ) ∈ O₀)
    (hb : (b : ℂ) ∈ O₁) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      g (-1) = (a : ℂ) ∧ g 1 = (b : ℂ) ∧ g '' closedBall 0 1 ⊆ O ∧
      IsOpen (g '' ball 0 1) ∧ g '' ball 0 1 ⊆ H ∧
      (g '' closedBall 0 1) ∩ (Complex.ofReal '' univ) ⊆ O₀ ∪ O₁ ∧
      (∀ x ∈ ({a,b} : Set ℝ), ∃ δ > 0, ball (x : ℂ) δ ∩ H ⊆ g '' ball 0 1) ∧
      g '' ball 0 1 = jordanIn (g '' sphere 0 1) ∧ arcInt w ⊆ g '' ball 0 1 := by
  have hK : IsCompact (arc w) := isCompact_Icc.image_of_continuousOn hw.1
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hBnd : arc w ⊆ ball 0 R := hr.trans (ball_subset_ball (le_max_left _ _))
  have haB : (a : ℂ) ∈ ball 0 R := hBnd ⟨0, by simp, hw.2.2.1⟩
  have hbB : (b : ℂ) ∈ ball 0 R := hBnd ⟨1, by simp, hw.2.2.2⟩
  let V := (H ∩ ball (0:ℂ) R)
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  obtain ⟨B,hB⟩ := exists_halfDisk_homeo hR
  change B '' ball 0 1 = V at hB
  have hBs : B '' sphere 0 1 = frontier V := by
    rw [← hB, ← B.image_frontier, frontier_ball (0:ℂ) one_ne_zero]
  have hreal (x : ℝ) (hx : (x : ℂ) ∈ ball 0 R) : (x : ℂ) ∈ frontier V := by
    rw [frontier, hVo.interior_eq]
    refine ⟨?_, ?_⟩
    · change (x : ℂ) ∈ closure (H ∩ ball 0 R)
      rw [inter_comm]
      refine isOpen_ball.inter_closure ⟨hx, ?_⟩
      change (x : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      simp
    · intro hx
      have h := hx.1
      change 0 < (x : ℂ).im at h
      simp at h
  let v := B.symm ∘ w
  have hv : IsArcFrom v (B.symm (a : ℂ)) (B.symm (b : ℂ)) :=
    ⟨B.symm.continuous.comp_continuousOn hw.1,
      fun x hx y hy he => hw.2.1 hx hy (B.symm.injective he),
      by simp [v,hw.2.2.1], by simp [v,hw.2.2.2]⟩
  have has : B.symm (a : ℂ) ∈ sphere 0 1 := by
    obtain ⟨z,hz,he⟩ := hBs.symm ▸ hreal a haB
    simpa [← he] using hz
  have hbs : B.symm (b : ℂ) ∈ sphere 0 1 := by
    obtain ⟨z,hz,he⟩ := hBs.symm ▸ hreal b hbB
    simpa [← he] using hz
  have hvint : arcInt v ⊆ ball 0 1 := by
    rintro _ ⟨t,ht,rfl⟩
    have hm : w t ∈ V := ⟨hin ⟨t,ht,rfl⟩,hBnd ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩⟩
    rw [← hB] at hm
    obtain ⟨z,hz,he⟩ := hm
    simpa [v,← he] using hz
  obtain ⟨F,hFc,hFi,hFb,hFs,hFw⟩ := exists_disk_straighten hv has hbs
    (fun he => hab (Complex.ofReal_injective (B.symm.injective he))) hvint
  let P := B ∘ F
  have hPc : ContinuousOn P (closedBall 0 1) := B.continuous.comp_continuousOn hFc
  have hPi : InjOn P (closedBall 0 1) := fun x hx y hy he => hFi hx hy (B.injective he)
  have hPb : P '' ball 0 1 = V := by rw [show P = B ∘ F from rfl,image_comp,hFb,hB]
  have hPs : P '' sphere 0 1 = frontier V := by rw [show P = B ∘ F from rfl,image_comp,hFs,hBs]
  have hPw (t : ℝ) (ht : t ∈ Icc 0 1) : P (u₀ t) = w t := by
    simp [P,hFw t ht,v]
  have hP0 : P (-1) = (a : ℂ) := by simpa [u₀,hw.2.2.1] using hPw 0 (by simp)
  have hP1 : P 1 = (b : ℂ) := by simpa [isArc_u₀.2.2.2,hw.2.2.2] using hPw 1 (by simp)
  have hdiam : P '' (Complex.ofReal '' Icc (-1) 1) ⊆ O := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have hs : (t+1)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he : u₀ ((t+1)/2) = (t : ℂ) := by unfold u₀; congr 1; ring
    rw [← he,hPw _ hs]
    exact htube ⟨_,hs,rfl⟩
  obtain ⟨g,hgc,hgi,hg0,hg1,hgO,hgo,hgV,hcontact,hcollar,hj,hcore⟩ :=
    exists_buffered_disk_with_diameter hPc hPi hPb hVo hO hdiam hO₀ hO₁ (hP0.symm ▸ ha) (hP1.symm ▸ hb)
  refine ⟨g,hgc,hgi,hg0.trans hP0,hg1.trans hP1,hgO,hgo,
    hgV.trans inter_subset_left,?_,?_,hj,?_⟩
  · rintro z ⟨hz,⟨x,-,rfl⟩⟩
    have hcl : g '' closedBall 0 1 ⊆ closure (g '' ball 0 1) := by
      rw [← closure_ball (0:ℂ) one_ne_zero]
      exact (by rw [closure_ball (0:ℂ) one_ne_zero]; exact hgc : ContinuousOn g (closure (ball 0 1))).image_closure
    have hxcl := closure_mono hgV (hcl hz)
    have hxb : (x : ℂ) ∈ frontier V := by
      rw [frontier,hVo.interior_eq]
      refine ⟨hxcl,?_⟩
      intro h
      have hi := h.1
      change 0 < (x : ℂ).im at hi
      simp at hi
    exact hcontact ⟨hz,hPs.symm ▸ hxb⟩
  · intro x hx
    have hxB : (x : ℂ) ∈ ball 0 R := by rcases hx with rfl | rfl <;> assumption
    obtain ⟨d,hd,hdB⟩ := Metric.isOpen_iff.1 isOpen_ball _ hxB
    obtain ⟨δ,hδ,hδg⟩ : ∃ δ > 0, ball (x : ℂ) δ ∩ V ⊆ g '' ball 0 1 := by
      rcases hx with rfl | rfl
      · simpa [hP0] using hcollar (-1) (by simp)
      · simpa [hP1] using hcollar 1 (by simp)
    refine ⟨min d δ, lt_min hd hδ, ?_⟩
    intro z hz
    exact hδg ⟨ball_subset_ball (min_le_right _ _) hz.1,
      hz.2, hdB (ball_subset_ball (min_le_left _ _) hz.1)⟩
  · rintro _ ⟨t,ht,rfl⟩
    have ht' : (2*t-1:ℝ)∈Ioo (-1) 1 := by constructor <;> linarith [ht.1,ht.2]
    rw [←hPw t (Ioo_subset_Icc_self ht)]
    exact hcore ⟨u₀ t,⟨2*t-1,ht',rfl⟩,rfl⟩

end IGBlueprint.Lib.N5_4
