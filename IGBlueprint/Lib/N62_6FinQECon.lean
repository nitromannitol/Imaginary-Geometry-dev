import IGBlueprint.Lib.N62_6FinQECmp

/-!
# Node 62.6, east: the conclusion for one good sample

`ea_conclude`: for a good sample the stage at the corner, seen in the half-plane, is a piece of the probe after its landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {k θ b l c₀ : ℝ} {d : Steps} {z : ℂ} {G : Set HField} {ρ : HField → Rec} {p : Side → Rec → ℝ} {x : Rec → ℝ} {t : ℚ → Rec → ℝ} {Z : HField → HField}
  {Φ : Curve × ℂ → ℂ} {T : HField} {i : Idx} {U : Set (Word × (Curve × HField))} {d₀ : ℕ → ℂ} {h g : HField}

/-- A shorter agreement, when the first curve is only known for a short time. -/
theorem lk_front {γ δ : ℝ → Sph} {S e t w : ℝ} (cγ : ContinuousOn γ (Icc 0 S)) (iγ : InjOn γ (Icc 0 S)) (hS : 0 < S) (hSe : S ≤ e)
    (cδ : ContinuousOn δ (Icc t w)) (iδ : InjOn δ (Icc t w)) (h : Lk γ δ 0 t e w) : ∃ q ∈ Icc t w, Lk γ δ 0 t S q := by
  have hin' : ∀ r ∈ Icc 0 S, γ r ∈ δ '' Icc t w := fun r hr => by rw [← h.image]; exact ⟨r, ⟨hr.1, hr.2.trans hSe⟩, rfl⟩
  set ρ := Function.invFunOn δ (Icc t w) with hρ
  have hρc := cont_invFunOn isCompact_Icc cδ iδ
  have q1 : ∀ r ∈ Icc 0 S, ρ (γ r) ∈ Icc t w ∧ δ (ρ (γ r)) = γ r := fun r hr =>
    ⟨Function.invFunOn_mem (hin' r hr), Function.invFunOn_eq (hin' r hr)⟩
  have q2 : ContinuousOn (fun r => ρ (γ r)) (Icc 0 S) := hρc.comp cγ hin'
  have q3 : InjOn (fun r => ρ (γ r)) (Icc 0 S) := fun a ha b hb e => iγ ha hb (by rw [← (q1 a ha).2, ← (q1 b hb).2]; exact congrArg δ e)
  have hz : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, hS.le⟩
  have hSS : S ∈ Icc 0 S := ⟨hS.le, le_rfl⟩
  have q0 : ρ (γ 0) = t := iδ (q1 0 hz).1 ⟨le_rfl, h.let_⟩ ((q1 0 hz).2.trans h.bot)
  have q4 : StrictMonoOn (fun r => ρ (γ r)) (Icc 0 S) := by
    rcases q2.strictMonoOn_of_injOn_Icc' hS.le q3 with h1 | h1
    · exact h1
    · exfalso
      have := h1 hz hSS hS
      simp only [q0] at this
      exact absurd (q1 S hSS).1.1 (not_le.2 this)
  have h6 := lk_of_time (γ := γ) (δ := δ) hS.le q2 q4.monotoneOn fun r hr => (q1 r hr).2
  rw [q0] at h6
  exact ⟨_, (q1 S hSS).1, h6⟩

/-- **The conclusion for one sample.** -/
theorem ea_conclude (hc : chi k ≠ 0) (hR : Read k θ d z G ρ p x t Z) (hΦ : ∀ (A : Curve) (z : ℂ) (x p : ℝ) (e : Side → ℝ), Slit A z x e p → ∀ w : ℂ, 0 ≤ w.im → Φ (A, w) = hf A w)
    (hh : h ∈ G) (hl : Loc d Φ p x .right i (ρ h)) (hU : Marked k U) {J : Set ℝ} {m q q' : ℝ} (Ha : EaH k (eaPhi k θ b i.1) c₀ d (ball (m:ℂ) q') T U d₀ J h)
    (Hj : EaJ k θ (eaPhi k θ b i.1) l c₀ (i.2.2.2/2) m q T Φ ρ p x t Z U h g) (hM : ρ h ∈ eaM Φ p (i.2.2.2/2) m q) {v : ℚ} {τ : ℝ} (Pa : Passes ⟨k,θ,d,z,h⟩ b v τ) (hvJ : (v:ℝ) ∈ J)
    (hin : ∀ s ∈ Icc 0 τ, (probe ⟨k,θ,d,z,h⟩ .right b v).run s ∈ pt '' ball (m:ℂ) q') {w : Word} {X : Curve} {hb : HField} (hX : (w, (X, hb)) ∈ U) {r : ℝ} {E : EndChart}
    (hE : E.sector r .right (pt 0)) (hp : E.pull k r hb = restrictField (hCap r) (slitF ⟨k,θ,d,z,h⟩ b)) :
    ∃ τ' ∈ Ioo τ 1, ∃ u ∈ Ioo (0 : ℝ) 1, (X.part 0 u).trace ⊆ E.f '' EndChart.base r ∧
      ContinuousOn ((⟨k,θ,d,z,h⟩ : Arrival).place .right ∘ E.inv r) (X.part 0 u).trace ∧ InjOn ((⟨k,θ,d,z,h⟩ : Arrival).place .right ∘ E.inv r) (X.part 0 u).trace ∧
      (X.part 0 u).map ((⟨k,θ,d,z,h⟩ : Arrival).place .right ∘ E.inv r) = (probe ⟨k,θ,d,z,h⟩ .right b v).part τ τ' := by
  have hpos : (0:ℝ) < i.2.2.2 := hl.pos
  have hin' : (⟨k,θ,d,z,h⟩ : Arrival).index = i.1 := (congrArg (fun r : Rec => r.2.1) (hR.record h hh)).trans hl.idx
  have hxx : (⟨k,θ,d,z,h⟩ : Arrival).x = x (ρ h) := hR.land h hh
  have hwl : (i.2.2.2 : ℝ) < p .right (ρ h) - (ρ h).2.2 := by have := hl.wall; simpa [Side.sign] using this
  obtain ⟨P1, P2, P3⟩ := place_disk hR hh (r := i.2.2.2/2/2) (by linarith)
  set φ := eaPhi k θ b i.1 with hφ
  have eL : probe ⟨k,θ,d,z,h⟩ .right b v = d.line k v φ h := probe_ea hin' v
  have hsim := Pa.simple
  have hlands := Pa.lands
  have hlt := Pa.lt
  have hτ := Pa.time
  rw [hxx] at hlt hlands
  rw [eL] at hin hsim hlands ⊢
  set Q := (⟨k,θ,d,z,h⟩ : Arrival).place .right with hQ
  set L := d.line k v φ h with hL
  set V := eaV k c₀ φ T v h with hV
  have gV : Good V := (Ha.host.facts v).1
  set V' := (two c₀ c₀).line k v φ (h + T) with hV'
  have eV : V' = V.map (translate ((v:ℝ):ℂ)) := line_chd _ _ _ _ _
  obtain ⟨κ, hκ⟩ := exists_mv gV.1 ((v:ℝ):ℂ)
  rw [← eV] at hκ
  have sV' : V'.Simple := by rw [eV]; exact simple_trn gV.1 _
  have tog : Together (ball (m:ℂ) q') L V' := Ha.host.tog v hvJ
  -- the landing, seen on `V`
  obtain ⟨s', hs', l1⟩ := tog.1 τ ⟨hτ.1.le, hτ.2⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hin s hs)
  obtain ⟨s, hs, hκs⟩ := hκ.surj (show s' ∈ Icc (0:ℝ) 1 from ⟨hs'.1, hs'.2.le⟩)
  have hrs : V'.run s' = translate ((v:ℝ):ℂ) (V.run s) := by rw [← hκs]; exact hκ.run s hs
  have hVs : V.run s = realPt (x (ρ h) - v) := by
    refine N5_2L.translate_injective ((v:ℝ):ℂ) (hrs.symm.trans (l1.top.symm.trans (hlands.trans ?_)))
    show pt ((x (ρ h) : ℝ) : ℂ) = pt (((x (ρ h) - v : ℝ) : ℂ) + ((v:ℝ):ℂ))
    congr 1; push_cast; ring
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun e => by
    rw [← e, show V.run 0 = pt 0 from gV.2.1] at hVs
    have h1 : (0:ℂ) = ((x (ρ h) - v : ℝ) : ℂ) := OnePoint.coe_injective hVs
    have h2 := congrArg Complex.re h1
    rw [Complex.zero_re, Complex.ofReal_re] at h2; linarith
  have hs1 : s < 1 := (hκ.lt_one hs).1 (by rw [hκs]; exact hs'.2)
  obtain ⟨e, he, w₀, hw₀, l2⟩ := ea_join hR hΦ hh Ha Hj (by linarith) (by linarith) hM hlt ⟨hs0, hs1⟩ hVs
  set Y := chd (two l c₀) k 0 φ g with hY
  have gY : Good Y := Hj.cor.good
  -- the germ
  set R := min r (i.2.2.2/2/2) with hRd
  have hR0 : 0 < R := lt_min hE.1 (by linarith)
  have sub1 : pt '' hdat 0 R ⊆ pt '' hdat 0 (i.2.2.2/2/2) := image_mono fun w hw => ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
  have hfl := germ_field (k := k) (φ := φ) (r := r) Hj.eq
  obtain ⟨u, hu, -, hsub, t₁, ht₁, ht0, l3⟩ := germ_step hU hE hX Hj.cor.mark gY.2.2.1 (R := R/2) (by linarith) (fun l' h1 h2 h3 => by
      rw [hp, slit_east hc hR hh hin']
      exact hfl l' h1 (by have := min_le_right r (i.2.2.2/2/2 : ℝ); linarith) h3) one_pos
  have hbase : pt '' hdat 0 (R/2) ⊆ EndChart.base r := by
    rintro _ ⟨w, hw, rfl⟩
    refine base_pts hw.1 ?_
    have h1 := hw.2
    rw [Complex.ofReal_zero, sub_zero] at h1
    have := min_le_left r (i.2.2.2/2/2 : ℝ); linarith
  have sub2 : pt '' hdat 0 (R/2) ⊆ pt '' hdat 0 (i.2.2.2/2/2) := (image_mono fun w hw => ⟨hw.1, hw.2.trans (by linarith)⟩ : pt '' hdat 0 (R/2) ⊆ pt '' hdat 0 R).trans sub1
  -- the inverse chart on the stage
  have cE : ContinuousOn (E.inv r) (E.f '' EndChart.base r) := N14_1.continuousOn_inverseOn (base_compact r) hE.2.2.1 hE.2.2.2.1
  have eE : ∀ q ∈ EndChart.base r, E.inv r (E.f q) = q := fun q hq => inv_of hE.2.2.2.1 hq
  have iE : InjOn (E.inv r) (E.f '' EndChart.base r) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h1
    rw [eE a ha, eE a' ha'] at h1; rw [h1]
  have mE : ∀ y ∈ Icc 0 u, X.run y ∈ E.f '' EndChart.base r ∧ E.inv r (X.run y) ∈ pt '' hdat 0 (i.2.2.2/2/2) := fun y hy => by
    obtain ⟨⟨a, ha, h1⟩, h2⟩ := hsub ⟨y, hy, rfl⟩
    refine ⟨h2, ?_⟩
    rw [← h1, eE a (hbase ha)]; exact sub2 ha
  have sX : X.Simple := (hU.2.1 _ hX).1.simple
  have iX : InjOn X.run (Icc 0 u) := InjOn.mono (Icc_subset_Icc le_rfl hu.2.le) sX
  have cα : ContinuousOn (E.inv r ∘ X.run) (Icc 0 u) := cE.comp (run_c X).continuousOn fun y hy => (mE y hy).1
  have iα : InjOn (E.inv r ∘ X.run) (Icc 0 u) := iE.comp iX fun y hy => (mE y hy).1
  -- the image of `Y` for a short time
  have ct := N5_2.continuous_translate (-((v:ℝ):ℂ))
  have kY : ∀ y ∈ Icc 0 t₁, Y.run y ∈ pt '' hdat 0 (i.2.2.2/2/2) := fun y hy => by
    have h1 : Y.run y ∈ Y.run '' Icc 0 t₁ := ⟨y, hy, rfl⟩
    rw [← l3.image] at h1
    obtain ⟨y', hy', h2⟩ := h1
    rw [← h2]; exact (mE y' hy').2
  have fY : ContinuousOn ((translate (-((v:ℝ):ℂ)) ∘ Q) ∘ Y.run) (Icc 0 t₁) := (ct.comp_continuousOn P1).comp (run_c Y).continuousOn kY
  have jY : InjOn ((translate (-((v:ℝ):ℂ)) ∘ Q) ∘ Y.run) (Icc 0 t₁) :=
    ((N5_2L.translate_injective _).injOn.comp P2 (mapsTo_univ _ _)).comp (InjOn.mono (Icc_subset_Icc le_rfl ht₁.le) gY.1) kY
  set e' := min e t₁ with he'
  have he0 : 0 < e' := lt_min he.1 ht0
  have hsub' : Icc 0 e' ⊆ Icc 0 t₁ := Icc_subset_Icc le_rfl (min_le_right _ _)
  obtain ⟨w₂, hw₂, l2'⟩ := lk_front (fY.mono hsub') (jY.mono hsub') he0 (min_le_left _ _) (run_c V).continuousOn (InjOn.mono (Icc_subset_Icc hs.1 hw₀.le) gV.1) l2
  -- the time until which `V'` stays in the ball
  have hs'B : V'.run s' ∈ pt '' ball (m:ℂ) q' := by rw [← l1.top]; exact hin τ ⟨hτ.1.le, le_rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).preimage (run_c V')) s' hs'B
  obtain ⟨W, hW, hκW⟩ := hκ.surj (show min (s' + ε/2) ((s'+1)/2) ∈ Icc (0:ℝ) 1 from
    ⟨le_min (by linarith [hs'.1]) (by linarith [hs'.1]), (min_le_right _ _).trans (by linarith [hs'.2])⟩)
  have hsW : s < W := (hκ.mono.lt_iff_lt hs hW).1 (by rw [hκs, hκW]; exact lt_min (by linarith) (by linarith [hs'.2]))
  obtain ⟨u₁, hu₁, w₁, hw₁, hwW, l4⟩ := lk_down (ψ := translate (-((v:ℝ):ℂ)) ∘ Q) l3 l2' cα iα gY.1 gV.1 ht0 ht₁.le he0 hs.1 (hw₂.2.trans hw₀.le) (fY.mono hsub') (jY.mono hsub') hsW
  have hw₁1 : w₁ ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hw₁.1.le, hw₁.2.trans (hw₂.2.trans hw₀.le)⟩
  set w' := κ w₁ with hw'
  have hsw' : s' < w' := by rw [← hκs]; exact hκ.mono hs hw₁1 hw₁.1
  have hw'W : w' ≤ min (s' + ε/2) ((s'+1)/2) := by rw [← hκW]; exact hκ.mono.monotoneOn hw₁1 hW hwW
  have hw'1 : w' < 1 := lt_of_le_of_lt (hw'W.trans (min_le_right _ _)) (by linarith [hs'.2])
  have l5 : Lk ((Q ∘ E.inv r) ∘ X.run) V'.run 0 s' u₁ w' := by
    have h1 := hκ.lkR hs hw₁1 l4
    rw [hκs] at h1
    have h2 : translate ((v:ℝ):ℂ) ∘ (translate (-((v:ℝ):ℂ)) ∘ Q) ∘ (E.inv r ∘ X.run) = (Q ∘ E.inv r) ∘ X.run := funext fun y => trn_forth _ _
    rwa [h2] at h1
  have hB' : V'.run '' Icc 0 w' ⊆ pt '' ball (m:ℂ) q' := by
    rintro _ ⟨y, hy, rfl⟩
    rcases le_total y s' with h1 | h1
    · have h2 : V'.run y ∈ V'.run '' Icc 0 s' := ⟨y, ⟨hy.1, h1⟩, rfl⟩
      rw [← l1.image] at h2
      obtain ⟨y', hy', h3⟩ := h2
      rw [← h3]; exact hin y' hy'
    · refine hball (a := y) ?_
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
      linarith [hy.2, hw'W, min_le_left (s' + ε/2) ((s'+1)/2)]
  -- back to the probe
  obtain ⟨τ', hτ', l6⟩ := tog.2 w' ⟨hs'.1.trans hsw'.le, hw'1⟩ hB'
  have l7 : Lk V'.run L.run s' τ w' τ' := l1.symm.tail l6 hsw'.le (run_c V').continuousOn (InjOn.mono (Icc_subset_Icc le_rfl hw'1.le) sV') (run_c L).continuousOn hsim hτ.2.le hτ'.2.le
  have l8 : Lk ((Q ∘ E.inv r) ∘ X.run) L.run 0 τ u₁ τ' := l5.trans' l7.symm
  have hττ : τ < τ' := lt_of_le_of_ne l7.let_ fun e1 => hsw'.ne' (sV' ⟨hs'.1.trans hsw'.le, hw'1.le⟩ ⟨hs'.1, hs'.2.le⟩
    (l7.top.trans ((congrArg L.run e1.symm).trans l7.bot.symm)))
  have hu1 : u₁ < 1 := hu₁.2.trans_lt hu.2
  have eT : (X.part 0 u₁).trace = X.run '' Icc 0 u₁ := N15_1.trace_part _ le_rfl hu₁.1.le hu1.le
  have mE' : ∀ y ∈ X.run '' Icc 0 u₁, y ∈ E.f '' EndChart.base r ∧ E.inv r y ∈ pt '' hdat 0 (i.2.2.2/2/2) := by
    rintro _ ⟨y, hy, rfl⟩; exact mE y ⟨hy.1, hy.2.trans hu₁.2⟩
  have c1 : ContinuousOn (Q ∘ E.inv r) (X.run '' Icc 0 u₁) := P1.comp (cE.mono fun y hy => (mE' y hy).1) fun y hy => (mE' y hy).2
  have c2 : InjOn (Q ∘ E.inv r) (X.run '' Icc 0 u₁) := P2.comp (iE.mono fun y hy => (mE' y hy).1) fun y hy => (mE' y hy).2
  refine ⟨τ', ⟨hττ, hτ'.2⟩, u₁, ⟨hu₁.1, hu1⟩, ?_, ?_, ?_, ?_⟩
  · rw [eT]; exact fun y hy => (mE' y hy).1
  · rw [eT]; exact c1
  · rw [eT]; exact c2
  · exact part_of_lk l8 le_rfl hu₁.1 hu1.le hτ.1.le hττ hτ'.2.le c1 (c2.comp (InjOn.mono (Icc_subset_Icc le_rfl hu1.le) sX) fun y hy => ⟨y, hy, rfl⟩) hsim

end IGBlueprint.Lib.N62_6Fin
