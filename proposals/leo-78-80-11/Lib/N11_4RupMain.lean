import IGBlueprint.Lib.S2_ReadUpMain

/-!
# Node 11.4: the reading of a chord at the two boxes, with the outer test

`ReadUpF`, `read_up_full` of the other group (branch group-a/open-pieces, a9b74882, `ReadUpMain`). The proof is that of
`read_up_unif` in `S2_ReadUpMain` with their part `hfollow` put in: what follows the first `v` of the second box follows its outer tube.
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Rup

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Cut
open IGBlueprint.R11w.Redrawn

noncomputable section

local notation "I" => unitInterval

/-- `ReadUpR` with the outer test at the second box: what follows the first `v` of that box follows its outer
tube. -/
def ReadUpF (k : ℝ) (J₀ J₁ : Junction) (d₀ : ChordData) (c : Side → Curve) (D₀ D₁ : ℝ) (Pc : Measure Curve)
    (E : Set Curve) (R : Curve → Curve) : Prop :=
  ∀ᵐ x ∂Pc, x ∈ E →
    let w := zoomEnd J₀.e (h₀ J₀ D₀) x
    let u := (box₀ J₀).box.toW w
    let μ := zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.fromW w)
    let z := zoomEnd J₁.e (h₁ J₁ D₁) μ
    (w ∈ (box₀ J₀).startEvent ∧ ∃ m, (xm k J₀ d₀ c D₀ D₁ u).Arc J₀ J₁ .redraw m ∧ m.Prefix μ ∧
      R x = (zoomEnd J₀.e (-(h₀ J₀ D₀)) ((box₀ J₀).box.crossing u)).join m) ∧
    (box₁ J₁).outer.follows (z.after (z.through (box₁ J₁).box.v))

/-- `ReadUpF` for a chord, with the least depths chosen before the domain. -/
theorem read_up_full {k : ℝ} (hk : ordinary k) {J₀ J₁ : Junction} (ok₀ : J₀.OK) (ok₁ : J₁.OK)
    (hbot : J₀.e = .bottom) (htop : J₁.e = .top) :
    ∃ Dmin : ℝ, ∀ d₀ : ChordData, d₀.good → d₀.w.legal → d₀.launch = pt 0 → d₀.goal = pole →
      ∀ D₀ D₁ : ℝ, Dmin ≤ D₀ → Dmin ≤ D₁ → ∀ c : Side → Curve,
      (∀ᵐ x ∂d₀.law k, x ∈ testE_up J₀ J₁ D₀ D₁ → x.openTrace ⊆ d₀.region) →
      ReadUpF k J₀ J₁ d₀ c D₀ D₁ (d₀.law k) (testE_up J₀ J₁ D₀ D₁)
        (fun x => x.betweenCuts (gates_up J₀ J₁ D₀ D₁)) := by
  have I0 : (0:ℝ) ∈ I := N11_3Fin.I0
  have I1 : (1:ℝ) ∈ I := N11_3Fin.I1
  have L0 : 0 < J₀.L := ok₀.pos
  have L1 : 0 < J₁.L := ok₁.pos
  obtain ⟨M₀, hM₀⟩ := family_level (ok₀.central.midCompact J₀.i).1
    (fun c hc => ⟨((ok₀.central.midCompact J₀.i).2 c hc).2.1, ((ok₀.central.midCompact J₀.i).2 c hc).1⟩) J₀.e
  obtain ⟨M₁, hM₁⟩ := family_level (ok₁.central.midCompact J₁.i).1
    (fun c hc => ⟨((ok₁.central.midCompact J₁.i).2 c hc).2.1, ((ok₁.central.midCompact J₁.i).2 c hc).1⟩) J₁.e
  refine ⟨2 * J₀.L + 2 * J₁.L + M₀ + M₁ + |(J₀.box .free).off| + |(J₁.box .free).off|, ?_⟩
  intro d₀ hd₀ hl₀ hla hgo D₀ D₁ hD₀ hD₁ c hop
  set A₀ := J₀.A.mid J₀.i with hA₀
  set A₁ := J₁.A.mid J₁.i with hA₁
  have big₀ : 2 * J₀.L + 2 * J₁.L + M₀ + M₁ ≤ h₀ J₀ D₀ := by
    unfold h₀
    have := neg_abs_le (J₀.box .free).off
    have := abs_nonneg (J₁.box .free).off
    linarith
  have big₁ : 2 * J₀.L + 2 * J₁.L + M₀ + M₁ ≤ h₁ J₁ D₁ := by
    unfold h₁
    have := neg_abs_le (J₁.box .free).off
    have := abs_nonneg (J₀.box .free).off
    linarith
  set t₀ := h₀ J₀ D₀ with ht₀
  set t₁ := h₁ J₁ D₁ with ht₁
  have M0 : (0:ℝ) ≤ M₀ := Nat.cast_nonneg _
  have M1 : (0:ℝ) ≤ M₁ := Nat.cast_nonneg _
  have v₀ := ok₀.valid.1 J₀.i
  have v₁ := ok₁.valid.1 J₁.i
  rw [← hA₀] at v₀
  rw [← hA₁] at v₁
  obtain ⟨hB₀, harea₀, -, -, -, hmar₀, -⟩ := v₀
  obtain ⟨hB₁, harea₁, -, -, -, hmar₁, -⟩ := v₁
  have lab₀ := ok₀.models.midBox J₀.i
  have lab₁ := ok₁.models.midBox J₁.i
  rw [← hA₀] at lab₀
  rw [← hA₁] at lab₁
  set F₀ := J₀.mid J₀.i with hF₀
  set F₁ := J₁.mid J₁.i with hF₁
  have box₀e : F₀.box = A₀.B := lab₀.box
  have box₁e : F₁.box = A₁.B := lab₁.box
  have hE : F₀.box.valid := box₀e ▸ hB₀
  have hArcs : N11_3Fin.Arcs F₀.box.w {c | F₀.front c} := front_arcsR lab₀.valid
  -- the facts on the gate
  set d := dz J₀ d₀ D₀ with hd
  have dgood : d.good := good_zoom_up hd₀ _ _
  have h0 : d.launch ∉ F₀.box.w := by
    have e : d.launch = pt 0 := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.launch = pt 0
      rw [hla, dil_zero_up]
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact pt0_off_up (hE.2.2 ⟨z, hz, h⟩)
  have hg : d.goal ∉ F₀.box.w := by
    have e : d.goal = pole := by
      change dilation (Real.exp (-(J₀.e.sign * h₀ J₀ D₀))) d₀.goal = pole
      rw [hgo]
      rfl
    rw [e]
    rintro ⟨z, ⟨hz, -⟩, h⟩
    exact pole_off_up (hE.2.2 ⟨z, hz, h⟩)
  have wsub : F₀.box.w ⊆ half := (line_subset_area _ _).trans hE.2.2
  obtain ⟨L, -, -, hL⟩ := gate_markov_stage k hk d dgood dgood.1 F₀.box.w (w_closed hE) wsub h0 hg
  set Q : Curve → Prop := fun u => (gateData k d F₀.box.w u).launch = u.finish ∧
    StageOf d.w (gateBack k d F₀.box.w u) ∧
    IGBlueprint.Lib.N14_4.mapOnTrace (closure half) d.f (gateBack k d F₀.box.w u) = u ∧
    (gateBack k d F₀.box.w u).trace ⊆ closure half with hQ
  have mW : Measurable F₀.box.toW := N11_3Fin.meas_toW hE
  have mstart : MeasurableSet F₀.startEvent := hArcs.meas.preimage mW
  have gateQ : ∀ᵐ u ∂((d.law k).restrict F₀.startEvent).map F₀.box.toW, Q u := by
    have hac : ((d.law k).restrict F₀.startEvent).map F₀.box.toW ≪
        ((d.law k).restrict {c | (c.through F₀.box.w).finish ∈ F₀.box.w ∧ c.through F₀.box.w ≠ c}).map
          (fun c => c.through F₀.box.w) := by
      refine Measure.absolutelyContinuous_of_le (Measure.map_mono ?_ mW)
      refine Measure.restrict_mono_ae ?_
      filter_upwards [N11_3Fin.ae_ends hk dgood (show d.w.legal from hl₀)] with c hc hs
      have hf : (F₀.box.toW c).finish ∈ F₀.box.w := hs.2.1
      refine ⟨hf, fun he => ?_⟩
      rw [show F₀.box.toW c = c from he, hc.2] at hf
      exact hg hf
    exact hac.ae_le (hL.mono fun u hu => ⟨hu.1.2.2.2.2.1, hu.2⟩)
  have dlaw : d.law k = (d₀.law k).map (zoomEnd J₀.e t₀) := zoom_law' hk hd₀ _ _
  have gate : ∀ᵐ x ∂d₀.law k, zoomEnd J₀.e t₀ x ∈ F₀.startEvent → Q (F₀.box.toW (zoomEnd J₀.e t₀ x)) := by
    have h := ae_of_ae_map mW.aemeasurable gateQ
    rw [ae_restrict_iff' mstart, dlaw] at h
    exact ae_of_ae_map (meas_zoom _ _).aemeasurable h
  -- the preimage of the chord
  have pre := pre_up hk hd₀ hl₀
  filter_upwards [pre, gate, hop] with x hpre hgate hopx hxE
  obtain ⟨q, qs, qh, qnr, qx⟩ := hpre
  obtain ⟨xm', fit₀, fit₁⟩ := hxE
  have hopen := hopx ⟨xm', fit₀, fit₁⟩
  obtain ⟨Gc, Ginj, xG, G0, G1, q1, qhalf⟩ := path_up hd₀ hla hgo qs qh qnr qx xm'.1 hopen
  set G : ℝ → Sph := d₀.f ∘ q.run with hG
  change G 0 = pt 0 at G0
  change G 1 = pole at G1
  have regsub : d₀.region ⊆ half := hd₀.2.2
  have Gin : ∀ s ∈ Ioo (0:ℝ) 1, G s ∈ half := fun s hs => regsub (mem_image_of_mem _ (qhalf s hs))
  have Gcl : MapsTo G I (closure half) := by
    have h := MapsTo.closure_of_continuousOn (s := Ioo (0:ℝ) 1) (t := half) (f := G) Gin
      (by rw [closure_Ioo zero_ne_one]; exact Gc)
    rwa [closure_Ioo zero_ne_one] at h
  -- the two zoomed paths
  set G₀ : ℝ → Sph := fun s => dilation (Real.exp t₀) (G s) with hG₀
  set G₁ : ℝ → Sph := fun s => dilation (Real.exp (-t₁)) (G s) with hG₁
  have dc : ∀ t : ℝ, Continuous (dilation (Real.exp t)) := fun t => N17_2Rev.continuous_dilation (Real.exp_pos t)
  have G₀c : ContinuousOn G₀ I := (dc t₀).comp_continuousOn Gc
  have G₁c : ContinuousOn G₁ I := (dc (-t₁)).comp_continuousOn Gc
  have G₀inj : InjOn G₀ I := fun a ha b hb h => Ginj ha hb (dil_inj_up _ h)
  have G₁inj : InjOn G₁ I := fun a ha b hb h => Ginj ha hb (dil_inj_up _ h)
  have G₀cl : MapsTo G₀ I (closure half) := fun s hs =>
    (dil_half_up t₀).closure (dc t₀) (Gcl hs)
  have G₁cl : MapsTo G₁ I (closure half) := fun s hs =>
    (dil_half_up (-t₁)).closure (dc (-t₁)) (Gcl hs)
  have ex₀ : Real.exp (-(J₀.e.sign * t₀)) = Real.exp t₀ := by
    rw [hbot]; congr 1; simp [End.sign]
  have ex₀' : Real.exp (-(J₀.e.sign * -t₀)) = Real.exp (-t₀) := by
    rw [hbot]; congr 1; simp [End.sign]
  have ex₁ : Real.exp (-(J₁.e.sign * t₁)) = Real.exp (-t₁) := by
    rw [htop]; congr 1; simp [End.sign]
  have Z₀ : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₀.e t₀ (seg G a b) = seg G₀ a b := fun a ha b hb =>
    zoom_seg_up Gc Gcl ha hb _ _ _ ex₀
  have Z₁ : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₁.e t₁ (seg G a b) = seg G₁ a b := fun a ha b hb =>
    zoom_seg_up Gc Gcl ha hb _ _ _ ex₁
  have Zi : ∀ a ∈ I, ∀ b ∈ I, zoomEnd J₀.e (-t₀) (seg G₀ a b) = seg G a b := by
    intro a ha b hb
    rw [zoom_seg_up G₀c G₀cl ha hb _ _ _ ex₀']
    congr 1
    funext s
    exact dil_exp' _ _
  set z₀ := zoomEnd J₀.e t₀ x with hz₀
  set z₁ := zoomEnd J₁.e t₁ x with hz₁
  have z₀e : z₀ = seg G₀ 0 1 := by rw [hz₀, xG, Z₀ 0 I0 1 I1]
  have z₁e : z₁ = seg G₁ 0 1 := by rw [hz₁, xG, Z₁ 0 I0 1 I1]
  have chord_of : ∀ (H : ℝ → Sph), ContinuousOn H I → InjOn H I → H 0 = pt 0 → H 1 = pole →
      MapsTo H I (closure half) → halfChord (seg H 0 1) ∧ (seg H 0 1).Simple := by
    intro H Hc Hi H0 H1 Hcl
    refine ⟨⟨?_, ?_, ?_⟩, simple_seg_up Hc Hi I0 I1 zero_ne_one⟩
    · rw [(N11_3Fin.seg_ends Hc I0 I1).1, H0]
    · rw [(N11_3Fin.seg_ends Hc I0 I1).2, H1]
    · rw [N11_3Fin.seg_trace Hc I0 I1]
      rintro _ ⟨s, hs, rfl⟩
      rw [uIcc_of_le zero_le_one] at hs
      exact Hcl hs
  have G₀0 : G₀ 0 = pt 0 := by simp only [hG₀, G0, dil_zero_up]
  have G₀1 : G₀ 1 = pole := by simp only [hG₀, G1, dil_pole_up]
  have G₁0 : G₁ 0 = pt 0 := by simp only [hG₁, G0, dil_zero_up]
  have G₁1 : G₁ 1 = pole := by simp only [hG₁, G1, dil_pole_up]
  have ch₀ := chord_of G₀ G₀c G₀inj G₀0 G₀1 G₀cl
  have ch₁ := chord_of G₁ G₁c G₁inj G₁0 G₁1 G₁cl
  rw [← z₀e] at ch₀
  rw [← z₁e] at ch₁
  have u₀ : A₀.uses J₀.e false z₀ := fit₀
  have u₁ : A₁.uses J₁.e false z₁ := fit₁
  have out₀ : J₀.e.outward z₀ = z₀ := by rw [hbot]; rfl
  have out₁ : J₁.e.outward z₁ = seg (fun s => G₁ (1 - s)) 0 1 := by
    rw [htop]
    show z₁.rev = _
    rw [z₁e, N11_3Fin.seg_rev G₁c I0 I1, seg_flip_up, sub_zero, sub_self]
  -- the times of the first box
  have pass₀ : A₀.B.passes (seg G₀ 0 1) := by
    have h := u₀.1
    rwa [out₀, z₀e] at h
  have p0 : (pt 0 : Sph) ∉ half := pt0_off_up
  have pp : pole ∉ half := pole_off_up
  obtain ⟨α, τ, α0, ατ, τ1, hαv, hτw, offv₀, offw₀⟩ :=
    cuts_up hB₀ G₀c G₀inj (G₀0 ▸ p0) (G₀1 ▸ pp) pass₀
  -- the times of the second box, read from infinity
  set H₁ : ℝ → Sph := fun s => G₁ (1 - s) with hH₁
  have flip : MapsTo (fun s : ℝ => 1 - s) I I := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have H₁c : ContinuousOn H₁ I := G₁c.comp (by fun_prop) flip
  have H₁inj : InjOn H₁ I := fun a ha b hb h => by
    have := G₁inj (flip ha) (flip hb) h
    linarith
  have pass₁ : A₁.B.passes (seg H₁ 0 1) := by
    have h := u₁.1
    rwa [out₁] at h
  have H₁0 : H₁ 0 = pole := by simp only [hH₁, sub_zero, G₁1]
  have H₁1 : H₁ 1 = pt 0 := by simp only [hH₁, sub_self, G₁0]
  obtain ⟨a₁, τ₁, a₁0, a₁τ, τ₁1, ha₁v, hτ₁w, offv₁, offw₁⟩ :=
    cuts_up hB₁ H₁c H₁inj (H₁0 ▸ pp) (H₁1 ▸ p0) pass₁
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 - a₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 - τ₁ := ⟨_, rfl⟩
  have T0 : 0 < T := by linarith
  have Tb : T < b := by linarith
  have b1 : b < 1 := by linarith
  have bI : b ∈ I := ⟨(T0.trans Tb).le, b1.le⟩
  have TI : T ∈ I := ⟨T0.le, (Tb.trans b1).le⟩
  have αI : α ∈ I := ⟨α0.le, (ατ.trans τ1).le⟩
  have τI : τ ∈ I := ⟨(α0.trans ατ).le, τ1.le⟩
  have hbv : G₁ b ∈ A₁.B.v := by rw [hb]; exact ha₁v
  have hTw : G₁ T ∈ A₁.B.w := by rw [hT]; exact hτ₁w
  have offb : ∀ s ∈ I, s < b → G₁ s ∉ A₁.B.v := fun s hs h hv => by
    refine offv₁ (1 - s) (flip hs) (by linarith) ?_
    simp only [hH₁, sub_sub_cancel]
    exact hv
  have offT : ∀ s ∈ I, T < s → G₁ s ∉ A₁.B.w := fun s hs h hw => by
    refine offw₁ (1 - s) (flip hs) (by linarith) ?_
    simp only [hH₁, sub_sub_cancel]
    exact hw
  obtain ⟨tW₀, crW₀, -, tV₀, fV₀, fW₀⟩ := box_cuts_up hB₀ G₀c α0 ατ τ1 hαv hτw offv₀ offw₀
  obtain ⟨tW₁, crW₁, -, tV₁, fV₁, fW₁⟩ := box_cuts_up hB₁ H₁c a₁0 a₁τ τ₁1 ha₁v hτ₁w offv₁ offw₁
  have tW₁' : A₁.B.toW (seg H₁ 0 1) = seg G₁ 1 T := by
    rw [tW₁, hH₁, seg_flip_up, sub_zero, ← hT]
  have crW₁' : A₁.B.crossing (seg G₁ 1 T) = seg G₁ b T := by
    rw [hH₁, seg_flip_up, seg_flip_up, sub_zero, ← hT, ← hb] at crW₁
    exact crW₁
  have fW₁' : A₁.B.fromW (seg H₁ 0 1) = seg G₁ T 0 := by
    rw [fW₁, hH₁, seg_flip_up, ← hT, sub_self]
  have fV₁' : A₁.B.fromV (seg H₁ 0 1) = seg G₁ b 0 := by
    rw [fV₁, hH₁, seg_flip_up, ← hb, sub_self]
  -- the levels
  have lev₀ : ∀ s ∈ I, G₀ s ∈ A₀.B.area → G s ≠ pole ∧ G s ≠ pt 0 ∧ -(J₀.L / 2) - t₀ ≤ level (G s) ∧
      level (G s) ≤ J₀.L / 2 - t₀ := fun s _ h => level_dil (s := t₀) (harea₀ h)
  have lev₁ : ∀ s ∈ I, G₁ s ∈ A₁.B.area → G s ≠ pole ∧ G s ≠ pt 0 ∧ -(J₁.L / 2) + t₁ ≤ level (G s) ∧
      level (G s) ≤ J₁.L / 2 + t₁ := fun s _ h => by
    have := level_dil (s := -t₁) (harea₁ h)
    simpa only [sub_neg_eq_add] using this
  have mar₀ := hmar₀ z₀ ch₀.1 ch₀.2
    u₀
  have early : ∀ s ∈ I, s ≤ τ → low (J₀.L - t₀) (G s) := by
    intro s hs h
    rcases le_or_gt s α with h1 | h1
    · have hsub := mar₀.1
      have e : End.bottom.outward z₀ = z₀ := rfl
      have e : ∀ c : Curve, J₀.e.outward c = c := fun c => by rw [hbot]; rfl
      rw [e, z₀e, tV₀, N11_3Fin.seg_trace G₀c I0 αI] at hsub
      have : G₀ s ∈ J₀.e.near (-J₀.L) := hsub ⟨s, mem_uIcc_of_le hs.1 h1, rfl⟩
      rw [hbot] at this
      have l : low (- -J₀.L) (G₀ s) := this
      rw [neg_neg] at l
      exact low_dil (s := t₀) l
    · have hac := pass₀
      have ac := hac.2.1
      have cr : A₀.B.crossing (seg G₀ 0 1) = seg G₀ α τ :=
        (box_cuts_up hB₀ G₀c α0 ατ τ1 hαv hτw offv₀ offw₀).2.2.1
      rw [cr] at ac
      have htr := ac.2.2.2.1
      rw [N11_3Fin.seg_trace G₀c αI τI] at htr
      have : G₀ s ∈ A₀.B.area := by
        obtain ⟨z, hz, e⟩ := htr ⟨s, mem_uIcc_of_le h1.le h, rfl⟩
        exact ⟨z, hz.1.1, e⟩
      have l := lev₀ s hs this
      exact Or.inr ⟨l.1, by linarith [l.2.2.2]⟩
  have high_b : G b ≠ pt 0 ∧ G b ≠ pole ∧ t₁ - J₁.L / 2 ≤ level (G b) := by
    have l := lev₁ b bI (line_subset_area _ _ hbv)
    exact ⟨l.2.1, l.1, by linarith [l.2.2.1]⟩
  have τT : τ < T := by
    by_contra h
    have l := lev₁ T TI (line_subset_area _ _ hTw)
    rcases early T TI (not_lt.1 h) with h0' | ⟨-, h0'⟩
    · exact l.2.1 h0'
    · linarith [l.2.2.1]
  have τb : τ < b := τT.trans Tb
  have αb : α < b := ατ.trans τb
  -- what the chord is on the boxes
  have front₀ : F₀.front (F₀.box.toW z₀) := by
    have h := stop_front (e := J₀.e) lab₀ ch₀.1 ch₀.2 u₀
    rwa [out₀] at h
  have front₁ : F₁.front (F₁.box.toW (seg H₁ 0 1)) := by
    have h := stop_front (e := J₁.e) lab₁ ch₁.1 ch₁.2 u₁
    rwa [out₁] at h
  have hwst : z₀ ∈ F₀.startEvent := front₀
  have ue : F₀.box.toW z₀ = seg G₀ 0 τ := by rw [box₀e, z₀e]; exact tW₀
  have Qu := hgate hwst
  rw [ue] at Qu
  have hfromW : F₀.box.fromW z₀ = seg G₀ τ 1 := by rw [box₀e, z₀e]; exact fW₀
  have hcross : F₀.box.crossing (seg G₀ 0 τ) = seg G₀ α τ := by rw [box₀e]; exact crW₀
  refine ⟨⟨hwst, seg G τ b, ?_⟩, ?hfollow⟩
  case hfollow =>
    change F₁.outer.follows ((zoomEnd J₁.e t₁ (zoomEnd J₀.e (-t₀) (F₀.box.fromW z₀))).after
      ((zoomEnd J₁.e t₁ (zoomEnd J₀.e (-t₀) (F₀.box.fromW z₀))).through F₁.box.v))
    rw [hfromW, Zi τ τI 1 I1, Z₁ τ τI 1 I1]
    have xI : (b - τ) / (1 - τ) ∈ I :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e : τ + (1 - τ) * ((b - τ) / (1 - τ)) = b := by
      have : 1 - τ ≠ 0 := by linarith
      field_simp
      ring
    have th : (seg G₁ τ 1).through F₁.box.v = seg G₁ τ b := by
      have h := N11_3Fin.seg_through_eq (A := F₁.box.v) G₁c τI I1 (box₁e ▸ (isCompact_line hB₁ 0).isClosed) xI
        (fun r hr h => by
          have h1 : r * (1 - τ) < b - τ := (lt_div_iff₀ (by linarith)).1 h
          rw [box₁e]
          refine offb _ (N11_3Fin.mid_mem τI I1 hr) ?_
          nlinarith) (by rw [e, box₁e]; exact hbv)
      rw [e] at h
      exact h
    have af := N11_3Fin.seg_after G₁c τI I1 xI
    rw [e] at af
    rw [th, af, lab₁.outer]
    have h : A₁.broad.follows (A₁.B.toV (J₁.e.outward z₁)).rev := u₁.2.2
    rw [out₁, tV₁, hH₁, seg_flip_up, sub_zero, ← hb] at h
    rwa [show (seg G₁ 1 b).rev = seg G₁ b 1 from N11_3Fin.seg_rev G₁c I1 bI] at h
  change (xm k J₀ d₀ c D₀ D₁ (F₀.box.toW z₀)).Arc J₀ J₁ .redraw (seg G τ b) ∧
    (seg G τ b).Prefix (zoomEnd J₀.e (-t₀) (F₀.box.fromW z₀)) ∧
    x.betweenCuts (gates_up J₀ J₁ D₀ D₁) =
      (zoomEnd J₀.e (-t₀) (F₀.box.crossing (F₀.box.toW z₀))).join (seg G τ b)
  rw [ue, hfromW, hcross, Zi τ τI 1 I1, Zi α αI τ τI]
  set u := seg G₀ 0 τ with hu
  have eh₀ : (xm k J₀ d₀ c D₀ D₁ u).height₀ J₀ .redraw = t₀ := rfl
  have eh₁ : (xm k J₀ d₀ c D₀ D₁ u).height₁ J₁ .redraw = t₁ := rfl
  have past : (xm k J₀ d₀ c D₀ D₁ u).past J₀ .redraw = u := by
    show zoomEnd J₀.e t₀ (zoomEnd J₀.e (-t₀) u) = u
    exact zoom_neg_cancel _ _ _
  have cross : (xm k J₀ d₀ c D₀ D₁ u).cross J₀ .redraw = seg G₀ α τ := by
    show F₀.box.crossing ((xm k J₀ d₀ c D₀ D₁ u).past J₀ .redraw) = _
    rw [past, hcross]
  have m₀ : zoomEnd J₀.e t₀ (seg G τ b) = seg G₀ τ b := Z₀ τ τI b bI
  have m₁ : zoomEnd J₁.e t₁ (seg G τ b) = seg G₁ τ b := Z₁ τ τI b bI
  have m₁r : (seg G₁ τ b).rev = seg G₁ b τ := N11_3Fin.seg_rev G₁c τI bI
  have tr : ∀ (H : ℝ → Sph), ContinuousOn H I → ∀ p ∈ I, ∀ r ∈ I, p ≤ r → (seg H p r).trace = H '' Icc p r := by
    intro H Hc p hp r hr h
    rw [N11_3Fin.seg_trace Hc hp hr, uIcc_of_le h]
  refine ⟨?_, ?_, ?_⟩
  · refine
      { simple := simple_seg_up Gc Ginj τI bI τb.ne
        start := ?_, inside := ?_, finish := ?_, first := ?_, central₀ := ?_, central₁ := ?_,
        crossing₁ := ?_, center₀ := ?_, center₁ := ?_ }
    · rw [(N11_3Fin.seg_ends Gc τI bI).1]
      show G τ = dilation (Real.exp (-(J₀.e.sign * -t₀))) ((gateData k d F₀.box.w u).launch)
      rw [ex₀', Qu.1, (N11_3Fin.seg_ends G₀c I0 τI).2]
      exact (dil_exp' _ _).symm
    · obtain ⟨-, ⟨cs, t, csG, -, t0, -, ye⟩, ymap, ycl⟩ := Qu
      set y := gateBack k d F₀.box.w u with hy
      have dfc : ContinuousOn d.f (closure half) := dgood.2.1.2
      have ymap' : y.map d.f = u := by
        rw [← IGBlueprint.Lib.N14_4.mapOnTrace_apply ycl]
        exact ymap
      have utr : d.f '' y.trace = G₀ '' Icc 0 τ := by
        have h1 : (y.map d.f).trace = d.f '' y.trace := by
          show (Curve.ofFun (d.f ∘ y.run)).trace = _
          have yc : ContinuousOn (d.f ∘ y.run) I :=
            dfc.comp (N11_3Fin.run_cont y) fun s hs => ycl ⟨s, hs, rfl⟩
          rw [IGBlueprint.Lib.N5_2.trace_ofFun yc, image_comp]
          rfl
        rw [← h1, ymap', tr G₀ G₀c 0 I0 τ τI τI.1]
      have dfq : ∀ s, d.f (q.run s) = G₀ s := by
        intro s
        show dilation (Real.exp (-(J₀.e.sign * t₀))) (d₀.f (q.run s)) = _
        rw [ex₀]
        rfl
      have dp : d.f pole = pole := by
        show dilation (Real.exp (-(J₀.e.sign * t₀))) (d₀.f pole) = pole
        rw [show d₀.f pole = pole from hgo]
        rfl
      have polecl : pole ∈ closure half := by
        have := Gcl I1
        rwa [G1] at this
      have inS := after_up dp polecl csG t0 ye G₀inj G₀1 (α0.trans ατ) τ1 utr dfq q1 qhalf
      have key : ∀ r ∈ Ioo τ b, G r ∈ (xm k J₀ d₀ c D₀ D₁ u).d.region := by
        intro r hr
        obtain ⟨w, hw, e⟩ := inS r ⟨hr.1, hr.2.trans b1⟩
        refine ⟨w, hw, ?_⟩
        show dilation (Real.exp (-(J₀.e.sign * -t₀))) (d.f (IGBlueprint.Lib.StrongMarkov.segChart y w)) = G r
        rw [ex₀', e, dfq]
        exact dil_exp' _ _
      exact inside_up Gc τI bI τb key
    · rw [eh₁, m₁, (N11_3Fin.seg_ends G₁c τI bI).2]
      show G₁ b ∈ F₁.box.v
      rw [box₁e]
      exact hbv
    · rw [eh₁, m₁, (N11_3Fin.seg_ends G₁c τI bI).2, tr G₁ G₁c τ τI b bI τb.le]
      rintro p ⟨⟨s, hs, rfl⟩, hv⟩
      change G₁ s ∈ F₁.box.v at hv
      rw [box₁e] at hv
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; rfl
      · exact absurd hv (offb s ⟨τI.1.trans hs.1, hs.2.trans b1.le⟩ h)
    · rw [eh₀, cross, m₀]
      have j := join_up G₀c αI bI ατ τb
      rw [j]
      have mid := ok₀.central.midArc J₀.i z₀ ⟨ch₀.1, ch₀.2, u₀⟩
      have cp : centralPart (J₀.A.mid J₀.i) J₀.e z₀ = seg G₀ α 1 := by
        show A₀.B.fromV (J₀.e.outward z₀) = _
        rw [out₀, z₀e]
        exact fV₀
      rw [cp] at mid
      have α1 : α < 1 := ατ.trans τ1
      have a1 : 0 < 1 - α := by linarith
      refine start_up G₀c αI I1 (div_pos (sub_pos.2 αb) a1) ((div_le_one a1).2 (by linarith)) (by field_simp; ring)
        (fun y yI yK => ?_) mid
      by_contra h
      have h' : b < α + (1 - α) * y := by
        have := (div_lt_iff₀ a1).1 (not_le.1 h)
        linarith
      have h1 := hM₀ _ yK
      rw [tr G₀ G₀c α αI _ (N11_3Fin.mid_mem αI I1 yI) (αb.le.trans h'.le)] at h1
      have h2 : G₀ b ∈ J₀.e.near (-(M₀:ℝ)) := h1 ⟨b, ⟨αb.le, h'.le⟩, rfl⟩
      rw [hbot] at h2
      have l : low (- -(M₀:ℝ)) (G₀ b) := h2
      rw [neg_neg] at l
      rcases low_dil (s := t₀) l with h3 | ⟨-, h3⟩
      · exact high_b.1 h3
      · linarith [high_b.2.2]
    · rw [eh₁, m₁, m₁r]
      have mid := ok₁.central.midArc J₁.i z₁ ⟨ch₁.1, ch₁.2, u₁⟩
      have cp : centralPart (J₁.A.mid J₁.i) J₁.e z₁ = seg G₁ b 0 := by
        show A₁.B.fromV (J₁.e.outward z₁) = _
        rw [out₁]
        exact fV₁'
      rw [cp] at mid
      have b0 : 0 < b := T0.trans Tb
      refine start_up G₁c bI I0 (div_pos (sub_pos.2 τb) b0) ((div_le_one b0).2 (by linarith [τI.1]))
        (by field_simp; ring) (fun y yI yK => ?_) mid
      by_contra h
      have h' : b + (0 - b) * y < τ := by
        have := (div_lt_iff₀ b0).1 (not_le.1 h)
        linarith
      have h1 := hM₁ _ yK
      rw [N11_3Fin.seg_trace G₁c bI (N11_3Fin.mid_mem bI I0 yI), uIcc_of_ge (h'.le.trans τb.le)] at h1
      have h2 : G₁ τ ∈ J₁.e.near (-(M₁:ℝ)) := h1 ⟨τ, ⟨h'.le, τb.le⟩, rfl⟩
      rw [htop] at h2
      have τ01 : τ ∈ Ioo (0:ℝ) 1 := ⟨α0.trans ατ, τ1⟩
      have hne0 : G τ ≠ pt 0 := fun h => p0 (h ▸ Gin τ τ01)
      have hne1 : G τ ≠ pole := fun h => pp (h ▸ Gin τ τ01)
      rcases early τ τI le_rfl with h3 | ⟨-, h3⟩
      · exact hne0 h3
      · exact level_near_top_up (s := t₁) (M := (M₁:ℝ)) hne0 hne1 (by linarith) h2
    · rw [eh₁, m₁, m₁r]
      show (seg G₁ b τ).through F₁.box.w ∈ F₁.K
      have th := thru_up G₁c bI τI τT Tb (A := F₁.box.w) (box₁e ▸ (isCompact_line hB₁ 2).isClosed)
        (box₁e ▸ hTw) (box₁e ▸ offT)
      rw [th]
      have h := front₁.2.2.1
      rw [box₁e, tW₁', crW₁'] at h
      exact h
    · rw [eh₀, m₀]
      have c0 := pass₀.2.2.1.2
      rw [fW₀, tr G₀ G₀c τ τI 1 I1 τ1.le] at c0
      show Disjoint (seg G₀ τ b).trace (interior (F₀.box.F '' _))
      rw [box₀e, tr G₀ G₀c τ τI b bI τb.le]
      exact c0.mono (image_mono (Icc_subset_Icc_right b1.le)) interior_subset
    · rw [eh₁, m₁, m₁r]
      have c1 := pass₁.2.2.1.2
      rw [fW₁', N11_3Fin.seg_trace G₁c TI I0, uIcc_of_ge TI.1] at c1
      show Disjoint (F₁.box.fromW (seg G₁ b τ)).trace (F₁.box.F '' _)
      have fw : A₁.B.fromW (seg G₁ b τ) = seg G₁ T τ := by
        show (seg G₁ b τ).after ((seg G₁ b τ).through A₁.B.w) = _
        rw [thru_up G₁c bI τI τT Tb (A := A₁.B.w) (isCompact_line hB₁ 2).isClosed hTw offT]
        exact from_up G₁c bI τI τT Tb
      rw [box₁e, fw, N11_3Fin.seg_trace G₁c TI τI, uIcc_of_ge τT.le]
      exact c1.mono_left (image_mono (Icc_subset_Icc_left τI.1))
  · have hx : (b - τ) / (1 - τ) ∈ I :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e : τ + (1 - τ) * ((b - τ) / (1 - τ)) = b := by
      have : 1 - τ ≠ 0 := by linarith
      field_simp
      ring
    have h := part_zero_up Gc τI I1 hx
    rwa [e] at h
  · have j := join_up Gc αI bI ατ τb
    rw [j]
    refine cut_up Gc xG xm'.2.1 hB₀ hB₁ αI bI hαv offv₀ hbv offb ?_ ?_
    · show dilation (Real.exp (End.bottom.sign * t₀)) '' A₀.B.v = _
      congr 2
      simp [End.sign]
    · show dilation (Real.exp (End.top.sign * t₁)) '' A₁.B.v = _
      congr 2
      simp [End.sign]

end

end IGBlueprint.R11w.Rup
