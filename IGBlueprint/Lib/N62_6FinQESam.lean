import IGBlueprint.Lib.N62_6FinQEEvt

/-!
# Node 62.6, east: one line from a genuine point

`ea_ok`: for a good sample of the two fields the line from the genuine point `ξ` is as asked in `EaEvt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k φ l c₀ R' : ℝ} {d : Steps} {F : ℂ → ℂ} {A : ℂ → ℝ} {B : Set ℂ} {J Ξ : Set ℝ} {T g h : HField} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ}
  {Ψ : SphereMap} {f : Sph → Sph}

/-- The lines do not touch the wall. -/
def Dry (k φ l c₀ : ℝ) (Ξ : Set ℝ) (g : HField) : Prop :=
  ∀ ξ ∈ Ξ, 0 < ξ → ∀ y : ℝ, y < 0 → y + ξ < 0 → realPt y ∉ (chd (two l c₀) k ξ φ g).trace

theorem pun_mem {y R : ℝ} : (y:ℂ) ∈ pun R ↔ |y| < R ∧ y ≠ 0 := by
  unfold pun
  rw [Set.mem_sdiff, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, mem_singleton_iff, Complex.ofReal_eq_zero]

/-- **One line.** -/
theorem ea_ok (hU : Marked k U) (Fr : Frame k Ψ F A (pun R') .right g h) (Ho : Host k φ c₀ d B T U d₀ J h) (Gu : Guest k φ (two l c₀) U d₀ Ξ F A (pun R') g)
    (hB : IsOpen B) (hBJ : ∀ z ∈ B, z.im = 0 → z.re ∈ J) (maps : MapsTo F ({z | 0 ≤ z.im} ∩ pun R') B) (hmo : StrictMonoOn (fun y : ℝ => (F y).re) (gen (pun R')))
    (hΞ : ∀ y ∈ gen (pun R'), (F y).re ∈ range ((↑) : ℚ → ℝ) → y ∈ Ξ) (h0 : (0:ℝ) ∈ Ξ) (dry : Dry k φ l c₀ Ξ g)
    (hf : EqOn f Ψ (pt '' hdat 0 (R'/2))) {ξ : ℝ} (hξ : 0 < ξ) (hξR : ξ < R') {v : ℚ} (hv : (v:ℝ) = (F ξ).re) :
    EaOk (chd (two l c₀) k 0 φ g) (chd (two l c₀) k ξ φ g) ((two c₀ c₀).line k v φ (h + T)) f (R'/2) ξ := by
  have hξO : ξ ∈ gen (pun R') := ⟨pun_mem.2 ⟨by rwa [abs_of_pos hξ], hξ.ne'⟩, hξ⟩
  have hξΞ : ξ ∈ Ξ := hΞ ξ hξO ⟨v, hv⟩
  have gX := (Gu.facts ξ hξΞ).1
  have gY := (Gu.facts 0 h0).1
  have hF0 : (F ξ).im = 0 := Fr.real ξ hξO.1 (by show 0 < (1:ℝ) * ξ; linarith)
  have hvJ : (v:ℝ) ∈ J := by
    rw [hv]; exact hBJ _ (maps ⟨(Complex.ofReal_im ξ).ge, hξO.1⟩) hF0
  set c := chd (two l c₀) k ξ φ g with hc
  set X := c.map (translate (ξ:ℂ)) with hX
  obtain ⟨κ, hκ⟩ := exists_mv gX.1 (ξ:ℂ)
  have sX : X.Simple := simple_trn gX.1 _
  have X1 : X.run 1 = pole := by
    have h1 := hκ.run 1 h11
    rw [hκ.one, show c.run 1 = pole from gX.2.2.1] at h1
    exact h1
  have X0 : X.run 0 = realPt ξ := by
    have h1 := hκ.run 0 h01
    rw [hκ.zero, show c.run 0 = pt 0 from gX.2.1] at h1
    refine h1.trans ?_
    show pt (0 + (ξ:ℂ)) = pt (ξ:ℂ)
    rw [zero_add]
  have P := Gu.pair 0 h0 ξ hξΞ
  have eX : ((two l c₀).line k ξ φ g).map (translate (-((0:ℝ):ℂ))) = X := by
    rw [line_chd, Complex.ofReal_zero, neg_zero]
    have : (translate 0 : SphereMap) = id := funext fun q => by
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + 0) = pt z; rw [add_zero]
    rw [this]; exact N1_1.map_id _
  rw [eX] at P
  -- no point of the line is the corner
  have hne : ∀ s ∈ Icc (0:ℝ) 1, translate (ξ:ℂ) (c.run s) ≠ pt 0 := fun s hs e => by
    refine Gu.miss ξ hξΞ hξ.ne' ⟨s, hs, ?_⟩
    have h1 := congrArg (translate (-(ξ:ℂ))) e
    rw [trn_back] at h1
    refine h1.trans ?_
    show pt (0 + -(ξ:ℂ)) = pt ((-ξ : ℝ) : ℂ)
    push_cast; rw [zero_add]
  have St := steps_of Fr Ho Gu hB hBJ maps hmo hΞ hξO hv fun s hs hin y hy hy0 hsy => by
    exfalso
    have hy0' : y < 0 := by have : (1:ℝ) * y < 0 := hy0; linarith
    refine dry ξ hξΞ hξ (y - ξ) (by linarith) (by linarith) ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
    have h1 := congrArg (translate (-(ξ:ℂ))) hsy
    rw [trn_back] at h1
    refine h1.trans ?_
    show pt ((y:ℂ) + -(ξ:ℂ)) = pt ((y - ξ : ℝ) : ℂ)
    push_cast; rfl
  refine ⟨gX, by have := P.off hξ.ne'; rwa [sub_zero] at this, late_of_agrees P.agrees gY sX X1, fun q hq hin => ?_⟩
  have hin' : ∀ s ∈ Icc (0:ℝ) q, X.run s ∈ pt '' hdat 0 (R'/2) := by
    rcases hq.1.eq_or_lt with e | hq0
    · intro s hs
      have : s = ((0:ℚ):ℝ) := by rw [Rat.cast_zero]; exact le_antisymm (by rw [e]; exact hs.2) hs.1
      rw [this]; exact hin 0 (by rw [Rat.cast_zero]; exact ⟨le_rfl, hq.1⟩)
    · have hcl : IsClosed (X.run ⁻¹' (pt '' hdat 0 (R'/2))) := (hdat_compact 0 _).isClosed.preimage (run_c X)
      have h1 : Icc (0:ℝ) q ⊆ closure (Ioo 0 (q:ℝ) ∩ range ((↑) : ℚ → ℝ)) := by
        rw [← closure_Ioo hq0.ne]
        exact closure_minimal ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo) isClosed_closure
      refine fun s hs => closure_minimal ?_ hcl (h1 hs)
      rintro _ ⟨hx, q', rfl⟩
      exact hin q' ⟨hx.1.le, hx.2.le⟩
  have hq1 : (q:ℝ) < 1 := lt_of_le_of_ne hq.2 fun e => by
    obtain ⟨w, -, h1⟩ := hin' q ⟨hq.1, le_rfl⟩
    rw [e, X1] at h1; exact OnePoint.coe_ne_infty _ h1
  rw [hf (hin' q ⟨hq.1, le_rfl⟩)]
  obtain ⟨κ', hκ'⟩ := exists_mv (Ho.facts v).1.1 ((v:ℝ):ℂ)
  have hL0 : ((two c₀ c₀).line k v φ (h + T)).run 0 = realPt v := by
    have h1 := hκ'.run 0 h01
    rw [hκ'.zero, show (chd (two c₀ c₀) k v φ (h + T)).run 0 = pt 0 from (Ho.facts v).1.2.1] at h1
    refine h1.trans ?_
    show pt (0 + ((v:ℝ):ℂ)) = pt ((v:ℝ):ℂ)
    rw [zero_add]
  rcases hq.1.eq_or_lt with e | hq0
  · rw [← e, X0]
    refine ⟨0, h01, hL0.trans ?_⟩
    show pt (((v:ℝ)):ℂ) = Ψ (pt (ξ:ℂ))
    rw [Fr.val ξ hξO.1 (Complex.ofReal_im ξ).ge]
    exact congrArg pt (Complex.ext (by rw [Complex.ofReal_re]; exact hv) (by rw [Complex.ofReal_im]; exact hF0.symm))
  obtain ⟨u, hu, hκu⟩ := hκ.surj hq
  have hu0 : 0 < u := (hκ.pos hu).1 (by rw [hκu]; exact hq0)
  have hu1 : u < 1 := (hκ.lt_one hu).1 (by rw [hκu]; exact hq1)
  have stay : ∀ r ∈ Icc 0 u, translate (ξ:ℂ) (c.run r) ∈ shut (pun R') := fun r hr => by
    have hr1 : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hu.2⟩
    obtain ⟨w, hw, e⟩ := hin' (κ r) ⟨(hκ.maps hr1).1, by rw [← hκu]; exact hκ.mono.monotoneOn hr1 hu hr.2⟩
    have e2 : pt w = translate (ξ:ℂ) (c.run r) := e.trans (hκ.run r hr1)
    refine ⟨w, ⟨hw.1, ?_, ?_⟩, e2⟩
    · have h2 : ‖w - ((0:ℝ):ℂ)‖ ≤ R'/2 := hw.2
      rw [Complex.ofReal_zero, sub_zero] at h2
      exact mem_ball_zero_iff.2 (by linarith)
    · intro h3
      rw [mem_singleton_iff] at h3
      exact hne r hr1 (by rw [← e2, h3])
  have h2 := frame_follow hU Fr St ⟨hu0, hu1⟩ stay
  have h3 : img Ψ ξ c '' Icc 0 u ⊆ pt '' B := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨w, hw, e⟩ := stay r hr
    refine ⟨F w, maps hw, ?_⟩
    show pt (F w) = Ψ (translate (ξ:ℂ) (c.run r))
    rw [← e, Fr.val w hw.2 hw.1]
  obtain ⟨t, ht, h4⟩ := ((Ho.tog v hvJ).upto h3).1 h2
  refine ⟨t, ⟨h4.let_, ht.le⟩, h4.top.symm.trans ?_⟩
  show Ψ (translate (ξ:ℂ) (c.run u)) = Ψ (X.run q)
  rw [← hκu]; exact congrArg Ψ (hκ.run u hu).symm

/-- **The lines do not touch the wall, almost surely.** -/
theorem ae_dry (hk : flowing k) (hl : l + φ * chi k ≤ -lam k * (1 + avoid k)) (hΞ : Ξ.Countable) (hw : ∀ ξ ∈ Ξ, ((two l c₀).word k ξ φ).legal) :
    ∀ᵐ g ∂(two l c₀).law, Dry k φ l c₀ Ξ g := by
  have hla := N9_5Fin.lam_pos hk.1
  refine (ae_ball_iff hΞ).2 fun ξ hξ => ?_
  filter_upwards [line_ae hk (two_valid l c₀) (x := ξ) (φ := φ) (ae_clear hk (hw ξ hξ))] with g hg h0 y hy hyξ hm
  refine hg .left y (by show 0 < (-1:ℝ) * y; linarith) (fun h1 => ?_) ?_ hm
  · rcases (N5_2Fin.word_marks (two_valid l c₀) k ξ φ y).1 h1 with h | h
    · exact hy.ne h
    · rw [two_limL, two_limR, ite_eq_left hyξ.le, ite_eq_left hyξ] at h
      exact h rfl
  · rw [two_left hk.1 l c₀ ξ hy hyξ, le_sub_iff_add_le, le_div_iff₀ hla]
    linarith

end IGBlueprint.Lib.N62_6Fin
