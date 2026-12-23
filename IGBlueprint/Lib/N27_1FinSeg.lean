import IGBlueprint.Lib.N27_1FinTrk
import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_5B

/-!
# Node 27.1: the segments of a chord in the nested caps of the corridor

`Rig` collects the corridor chart and the chart of a two-ended region inside it. `Rig.seg_raw`: the
segment of a simple chord in the cap of index `n` is the image of the chord up to its first exit.
`Rig.exit_tendsto`: the first exits increase to the end of the chord in the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

local notation "I" => unitInterval

/-- The corridor with a region chart. -/
structure Rig (K : Set ℂ) (o : Opening) (s : ℝ) (G k₀ Q : ℂ → ℂ) (δ : ℝ) (G₂ k₂ : ℂ → ℂ) (δ₂ d : ℝ) : Prop where
  C : Corr K o s G k₀ Q δ
  h₂ : CapChart G₂ δ₂ k₂
  hm : MapsTo k₂ (ball 0 δ₂) (ball 0 δ)
  d0 : 0 < d
  dδ : d < δ₂

/-- The nests. -/
abbrev nst (G k₀ G₂ k₂ : ℂ → ℂ) (d : ℝ) (n : ℕ) : Nest := inest (G ∘ G₂) (k₀ ∘ k₂) (n + 1) d

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} {G₂ k₂ : ℂ → ℂ} {δ₂ d : ℝ}

/-- The inner cap in the corridor coordinate. -/
theorem Rig.inner_region (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (n : ℕ) :
    CapRegion (hat G₂ k₂ ((-(d / 4) : ℝ) : ℂ)).re (hat G₂ k₂ ((d / 4 : ℝ) : ℂ)).re
      (hat G₂ k₂ ∘ karc (n + 1) (d / 4)) (G₂ '' kcap (n + 1) (d / 4)) :=
  R.h₂.icap_region (by positivity) (by linarith [R.d0]) (by linarith [R.d0, R.dδ])

theorem Rig.inner_closure (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (n : ℕ) {z : ℂ}
    (hz : z ∈ closure (G₂ '' kcap (n + 1) (d / 4))) :
    ∃ v ∈ closure (kcap (n + 1) (d / 4)), v ∈ S0 δ₂ ∧ hat G₂ k₂ v ∈ S0 δ ∧ z = hat G₂ k₂ v := by
  have hd := R.d0
  have hr := kcap_region (h := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
  rw [R.h₂.closure_image hr (by linarith [R.dδ]) (by linarith [R.dδ])] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hv' : v ∈ S0 δ₂ := R.h₂.dom' hr (by linarith [R.dδ]) (by linarith [R.dδ]) hv
  exact ⟨v, hv, hv', R.C.chart.hat_mem R.h₂ R.hm hv', rfl⟩

theorem Rig.kcap_sub (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (n : ℕ) :
    closure (kcap (n + 1) (d / 4)) ⊆ closure (kcap ((n : ℝ) + 1 + 2) (d / 2)) := by
  have hd := R.d0
  rw [closure_kcap (by positivity) (by linarith), closure_kcap (by positivity) (by linarith)]
  rintro z ⟨h1, h2⟩
  exact ⟨h1, by nlinarith⟩

/-- A point of the image caps, seen on the sphere. -/
theorem Rig.outer_mem (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (n : ℕ) {v : ℂ}
    (hv : v ∈ closure (kcap ((n : ℝ) + 1 + 2) (d / 2))) :
    pt (hat G k₀ (hat G₂ k₂ v)) ∈ closure (onSphere (nst G k₀ G₂ k₂ d n).outer.inside) := by
  have hd := R.d0
  have hc := R.C.chart.comp R.h₂ R.hm
  have hr := kcap_region (h := (n : ℝ) + 1 + 2) (d := d / 2) (by positivity) (by linarith)
  have hri := hc.icap_region (a := (n : ℝ) + 1 + 2) (d := d / 2) (by positivity) (by linarith)
    (by linarith [R.dδ])
  have h1 : onSphere (nst G k₀ G₂ k₂ d n).outer.inside = pt '' ((G ∘ G₂) '' kcap ((n : ℝ) + 1 + 2) (d / 2)) :=
    hri.onS
  rw [h1, hri.closure_pt, hc.closure_image hr (by linarith [R.dδ]) (by linarith [R.dδ])]
  have hv' : v ∈ S0 δ₂ := R.h₂.dom' hr (by linarith [R.dδ]) (by linarith [R.dδ]) hv
  exact ⟨_, ⟨v, hv, rfl⟩, by rw [R.C.chart.hat_comp R.h₂ R.hm hv']⟩

theorem Rig.edge_eq (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (n : ℕ) :
    (nst G k₀ G₂ k₂ d n).inner.edge.trace =
      pt '' (hat G k₀ '' ((hat G₂ k₂ ∘ karc (n + 1) (d / 4)) '' I)) := by
  have hd := R.d0
  have hc := R.C.chart.comp R.h₂ R.hm
  have hri := hc.icap_region (a := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith) (by linarith [R.dδ])
  have hr := kcap_region (h := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
  show (Curve.ofFun (pt ∘ (hat (G ∘ G₂) (k₀ ∘ k₂) ∘ karc (n + 1) (d / 4)))).trace = _
  rw [edge_trace hri.arc.cont, ← image_comp (hat G k₀)]
  congr 1
  refine image_congr fun t ht => ?_
  have hv : karc ((n : ℝ) + 1) (d / 4) t ∈ closure (kcap (n + 1) (d / 4)) := hr.arc_sub ⟨t, ht, rfl⟩
  exact R.C.chart.hat_comp R.h₂ R.hm (R.h₂.dom' hr (by linarith [R.dδ]) (by linarith [R.dδ]) hv)

variable {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ}

theorem Rig.embed_eq (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (w : Word) {u : ℂ} (hu : u ∈ S0 δ) :
    (lch w G k₀ δ ℓ₃).embed (pt (hat G k₀ u)) = pt u := by
  show pt (back G k₀ δ (hat G k₀ u)) = _
  rw [R.C.chart.back_hat hu]

theorem Rig.launch_edge (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (w : Word) (n : ℕ) :
    (lch w G k₀ δ ℓ₃).embed '' (nst G k₀ G₂ k₂ d n).inner.edge.trace =
      pt '' ((hat G₂ k₂ ∘ karc (n + 1) (d / 4)) '' I) := by
  rw [R.edge_eq n, image_image, image_image]
  refine image_congr fun z hz => ?_
  obtain ⟨v, -, -, h1, rfl⟩ := R.inner_closure n ((R.inner_region n).arc_sub hz)
  exact R.embed_eq w h1

/-- **The segment of a chord.** -/
theorem Rig.seg_raw (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {w : Word}
    (hw : w.ready) (n : ℕ) {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0) {b : ℝ} (hb : b ∈ Ioc 0 1)
    (hH : ∀ t ∈ Icc 0 b, ∃ z : ℂ, 0 ≤ z.im ∧ c.run t = pt z)
    (hend : value (c.run b) ∉ closure (G₂ '' kcap (n + 1) (d / 4))) :
    ∃ F ∈ Ioo 0 b, value (c.run F) ∈ (hat G₂ k₂ ∘ karc (n + 1) (d / 4)) '' I ∧
      (∀ t ∈ Icc 0 F, ∃ v ∈ closure (kcap (n + 1) (d / 4)), v ∈ S0 δ₂ ∧ hat G₂ k₂ v ∈ S0 δ ∧
        value (c.run t) = hat G₂ k₂ v) ∧
      ∃ p : RawCurve, Function.Injective p ∧ (lch w G k₀ δ ℓ₃).segment (nst G k₀ G₂ k₂ d n) c = Curve.ofRaw p ∧
        ∀ u : I, p u = pt (hat G k₀ (value (c.run (F * u)))) := by
  have hd := R.d0
  have hri := R.inner_region n
  have hN : (nst G k₀ G₂ k₂ d n).valid := (R.C.chart.comp R.h₂ R.hm).inest_valid (by positivity) hd R.dδ
  have hA := launch_valid R.C L R.h₂ R.hm (a := (n : ℝ) + 1) (d := d) (by positivity) hd R.dδ hw
  have hrun : ∀ t ∈ Icc 0 b, c.run t = pt (value (c.run t)) := fun t ht => by
    obtain ⟨z, -, hz⟩ := hH t ht; rw [hz]; rfl
  have him : ∀ t ∈ Icc 0 b, 0 ≤ (value (c.run t)).im := fun t ht => by
    obtain ⟨z, h1, hz⟩ := hH t ht; rw [hz]; exact h1
  have hcont : ContinuousOn (fun t => value (c.run t)) (Icc 0 b) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run c).continuousOn (s := Icc 0 b)).congr fun t ht => (hrun t ht).symm
  have hst : value (c.run 0) = 0 := by
    have : c.run 0 = pt 0 := h0
    rw [this]; rfl
  obtain ⟨F, hF, hFE, hFb⟩ := hri.first_exit hb.1 hcont hst him hend
  have hF1 : F ∈ I := ⟨hF.1.le, hF.2.le.trans hb.2⟩
  have hin : ∀ t ∈ Icc 0 F, ∃ v ∈ closure (kcap (n + 1) (d / 4)), v ∈ S0 δ₂ ∧ hat G₂ k₂ v ∈ S0 δ ∧
      value (c.run t) = hat G₂ k₂ v := fun t ht => by
    refine R.inner_closure n ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]; exact hri.arc_sub hFE
    · exact (hFb t ⟨ht.1, h1⟩).1
  refine ⟨F, hF, hFE, hin, ?_⟩
  set A := (lch w G k₀ δ ℓ₃).embed '' (nst G k₀ G₂ k₂ d n).inner.edge.trace with hAdef
  have hAe := R.launch_edge (ℓ₃ := ℓ₃) w n
  have hfirst : c.firstTime A = F := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨hF1, ?_⟩)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rw [hAdef, hAe, hrun F ⟨hF.1.le, hF.2.le⟩]; exact ⟨_, hFE, rfl⟩
    · rintro x (rfl | ⟨hx, hxA⟩)
      · exact hF1.2
      · by_contra hlt
        have hlt : x < F := not_le.1 hlt
        have h1 := (hFb x ⟨hx.1, hlt⟩).2
        rw [hAdef, hAe, hrun x ⟨hx.1, (hlt.trans hF.2).le⟩] at hxA
        obtain ⟨y, hy, he⟩ := hxA
        rw [OnePoint.coe_injective he] at hy
        exact h1 hy
  -- the cut path stays in the compact set on which the inverse is continuous
  have hKc := N4_1.isCompact_F hN hA
  have hinv := N4_1.continuousOn_inverseOn hN hA
  have hsubI : ∀ u : I, 0 + (F - 0) * (u : ℝ) = F * u := fun u => by ring
  have hmem : ∀ u : I, F * (u : ℝ) ∈ Icc 0 F := fun u =>
    ⟨mul_nonneg hF.1.le u.2.1, mul_le_of_le_one_right hF.1.le u.2.2⟩
  have hcl : ∀ v ∈ closure (kcap ((n : ℝ) + 1) (d / 4)), v ∈ S0 δ₂ →
      pt (hat G k₀ (hat G₂ k₂ v)) ∈ closure (onSphere (nst G k₀ G₂ k₂ d n).inner.inside) := by
    intro v hv hv'
    have hc := R.C.chart.comp R.h₂ R.hm
    have hr := kcap_region (h := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
    have hri' := hc.icap_region (a := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
      (by linarith [R.dδ])
    have h1 : onSphere (nst G k₀ G₂ k₂ d n).inner.inside = pt '' ((G ∘ G₂) '' kcap ((n : ℝ) + 1) (d / 4)) :=
      hri'.onS
    rw [h1, hri'.closure_pt, hc.closure_image hr (by linarith [R.dδ]) (by linarith [R.dδ])]
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [R.C.chart.hat_comp R.h₂ R.hm hv']⟩
  have hpK : ∀ u : I, N4_5B.partP c 0 F u ∈
      (lch w G k₀ δ ℓ₃).embed '' closure (onSphere (nst G k₀ G₂ k₂ d n).inner.inside) := fun u => by
    obtain ⟨v, hv, hv', hv'', he⟩ := hin _ (hmem u)
    refine ⟨_, hcl v hv hv', ?_⟩
    rw [R.embed_eq w hv'']
    show pt _ = c.run (0 + (F - 0) * u)
    rw [hsubI, hrun _ ⟨(hmem u).1, (hmem u).2.trans hF.2.le⟩, he]
  have hval : ∀ u : I, InverseOn (lch w G k₀ δ ℓ₃).embed
      (closure (onSphere (nst G k₀ G₂ k₂ d n).outer.inside)) (N4_5B.partP c 0 F u) =
        pt (hat G k₀ (value (c.run (F * u)))) := fun u => by
    obtain ⟨v, hv, hv', hv'', he⟩ := hin _ (hmem u)
    have h1 : N4_5B.partP c 0 F u = pt (hat G₂ k₂ v) := by
      show c.run (0 + (F - 0) * u) = _
      rw [hsubI, hrun _ ⟨(hmem u).1, (hmem u).2.trans hF.2.le⟩, he]
    have h2 := R.outer_mem n (R.kcap_sub n hv)
    have h3 := Classical.epsilon_spec (p := fun x => x ∈ closure (onSphere (nst G k₀ G₂ k₂ d n).outer.inside) ∧
      (lch w G k₀ δ ℓ₃).embed x = N4_5B.partP c 0 F u) ⟨_, h2, by rw [R.embed_eq w hv'', h1]⟩
    rw [he]
    refine hA.2.2.2.1 h3.1 h2 ?_
    exact h3.2.trans (h1.trans (R.embed_eq w hv'').symm)
  refine ⟨N17_2Chart.comp _ (N4_5B.partP c 0 F) hinv hpK, ?_, ?_, hval⟩
  · intro u u' he
    have h1 : pt (hat G k₀ (value (c.run (F * u)))) = pt (hat G k₀ (value (c.run (F * u')))) := by
      rw [← hval u, ← hval u']; exact he
    obtain ⟨v, -, -, hv, he1⟩ := hin _ (hmem u)
    obtain ⟨v', -, -, hv', he1'⟩ := hin _ (hmem u')
    rw [he1, he1'] at h1
    have h2 := R.C.chart.injS0 hv hv' (OnePoint.coe_injective h1)
    rw [← he1, ← he1'] at h2
    have h3 : c.run (F * u) = c.run (F * u') := by
      rw [hrun _ ⟨(hmem u).1, (hmem u).2.trans hF.2.le⟩, hrun _ ⟨(hmem u').1, (hmem u').2.trans hF.2.le⟩, h2]
    have h4 := hs ⟨(hmem u).1, (hmem u).2.trans hF1.2⟩ ⟨(hmem u').1, (hmem u').2.trans hF1.2⟩ h3
    exact Subtype.ext (mul_left_cancel₀ hF.1.ne' h4)
  · show (c.through A).map _ = _
    unfold Curve.through
    rw [hfirst, N4_5B.part_eq]
    exact N17_2Chart.map_ofRaw hKc hpK hinv

/-- The first exits increase to the end of the chord. -/
theorem Rig.exit_tendsto (R : Rig K o s G k₀ Q δ G₂ k₂ δ₂ d) {β : ℝ → ℂ} {b : ℝ}
    (hc : ContinuousOn β (Icc 0 b)) (h0 : β 0 = 0) (hH : ∀ t ∈ Ioo 0 b, β t ∈ G₂ '' H) {F : ℕ → ℝ}
    (hF : ∀ n, F n ∈ Ioo 0 b)
    (hFE : ∀ n : ℕ, β (F n) ∈ (hat G₂ k₂ ∘ karc ((n : ℝ) + 1) (d / 4)) '' I) : Tendsto F atTop (𝓝 b) := by
  have hd := R.d0
  have hb : 0 < b := (hF 0).1.trans (hF 0).2
  have hdδ := R.dδ
  -- the arc is off the open caps
  have hoff : ∀ (n : ℕ) (v : ℂ), v ∈ S0 δ₂ → β (F n) = hat G₂ k₂ v →
      v.re ^ 2 + v.im ^ 2 - 2 * ((n : ℝ) + 1) * v.im = (d / 4) ^ 2 := by
    intro n v hv he
    obtain ⟨t, ht, h1⟩ := hFE n
    have hr := kcap_region (h := (n : ℝ) + 1) (d := d / 4) (by positivity) (by linarith)
    have h2 : karc ((n : ℝ) + 1) (d / 4) t ∈ S0 δ₂ :=
      R.h₂.dom' hr (by linarith) (by linarith) (hr.arc_sub ⟨t, ht, rfl⟩)
    have h3 := R.h₂.injS0 h2 hv (h1.trans he)
    rw [← h3]
    exact karc_normSq (by positivity) (by linarith) t
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (hF n).2.trans ha⟩
  -- a neighbourhood of the start
  obtain ⟨ρ, hρ, hρ'⟩ : ∃ ρ > 0, ∀ p ∈ ball (0 : ℂ) ρ, ∃ v ∈ ball (0 : ℂ) (d / 4), p = hat G₂ k₂ v := by
    have h1 : hat G₂ k₂ '' ball (0 : ℂ) (d / 4) ∈ 𝓝 (0 : ℂ) := by
      have ho : IsOpen (hat G₂ k₂ '' ball (0 : ℂ) (d / 4)) :=
        SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball
          (R.h₂.diffS0.mono fun z hz => Or.inr (ball_subset_ball (by linarith) hz))
          (R.h₂.injS0.mono fun z hz => Or.inr (ball_subset_ball (by linarith) hz))
      refine ho.mem_nhds ⟨0, mem_ball_self (by linarith), R.h₂.hat_zero⟩
    obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨ρ, hρ, fun p hp => by obtain ⟨v, hv, rfl⟩ := h2 hp; exact ⟨v, hv, rfl⟩⟩
  have hsm : Tendsto β (𝓝[Icc 0 b] 0) (𝓝 0) := by
    have := (hc 0 ⟨le_rfl, hb.le⟩).tendsto; rwa [h0] at this
  obtain ⟨η, hη, hη'⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsm ρ hρ
  -- early exits do not happen
  have hearly : ∀ n, η ≤ F n := fun n => by
    by_contra h1
    have h1 : F n < η := not_le.1 h1
    have h2 := hη' (x := F n) ⟨(hF n).1.le, (hF n).2.le⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hF n).1]; exact h1)
    obtain ⟨v, hv, he⟩ := hρ' _ h2
    have hvS : v ∈ S0 δ₂ := Or.inr (ball_subset_ball (by linarith) hv)
    have h3 := hoff n v hvS he
    obtain ⟨z, hz, hz'⟩ := hH _ (hF n)
    have h4 : v ∈ H := by
      rw [mem_H, ← R.h₂.im_pos hvS, ← he, ← hz']; exact R.h₂.maps hz
    have h5 : 0 < v.im := h4
    have h6 : v.re ^ 2 + v.im ^ 2 < (d / 4) ^ 2 := by
      have h7 := mem_ball_zero_iff.1 hv
      have h8 := Complex.normSq_eq_norm_sq v
      rw [Complex.normSq_apply] at h8
      nlinarith [norm_nonneg v]
    nlinarith [mul_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) h5]
  rcases le_or_gt a 0 with ha0 | ha0
  · exact Eventually.of_forall fun n => ha0.trans_lt (hF n).1
  -- the compact part
  have hsub : Icc η a ⊆ Ioo 0 b := fun t ht => ⟨hη.trans_le ht.1, ht.2.trans_lt ha⟩
  let g : ℝ → ℂ := fun t => back G₂ k₂ δ₂ (β t)
  have hg : ∀ t ∈ Ioo 0 b, g t ∈ H ∧ β t = hat G₂ k₂ (g t) := fun t ht => by
    obtain ⟨z, hz, hz'⟩ := hH t ht
    have h1 : β t = hat G₂ k₂ z := by rw [hat_up hz, hz']
    have h2 : g t = z := by show back _ _ _ _ = _; rw [h1, R.h₂.back_hat (Or.inl hz)]
    rw [h2]; exact ⟨hz, h1⟩
  have hgc : ContinuousOn g (Icc η a) := fun t ht => by
    have h1 := hg t (hsub ht)
    have h2 : ContinuousAt (back G₂ k₂ δ₂) (β t) := by
      rw [h1.2]; exact R.h₂.cont_back (Or.inl h1.1)
    exact h2.comp_continuousWithinAt ((hc.mono fun u hu => Ioo_subset_Icc_self (hsub hu)) t ht)
  rcases (Icc η a).eq_empty_or_nonempty with he | hne
  · refine Eventually.of_forall fun n => ?_
    have h1 : a < η := by rw [Icc_eq_empty_iff, not_le] at he; exact he
    exact h1.trans_le (hearly n)
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne (Complex.continuous_im.comp_continuousOn hgc)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have hm : 0 < (g t₁).im := (hg t₁ (hsub ht₁)).1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (M ^ 2 / (2 * (g t₁).im))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  by_contra h1
  have h1 : F n ≤ a := not_lt.1 h1
  have h2 : F n ∈ Icc η a := ⟨hearly n, h1⟩
  have h3 := hg (F n) (hF n)
  have h4 := hoff n _ (Or.inl h3.1) h3.2
  have h5 : (g t₁).im ≤ (g (F n)).im := hmin h2
  have h6 := hM _ h2
  have h7 := Complex.normSq_eq_norm_sq (g (F n))
  rw [Complex.normSq_apply] at h7
  have h8 : M ^ 2 < 2 * (n : ℝ) * (g t₁).im := by
    rw [div_lt_iff₀ (by positivity)] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h9 : ‖g (F n)‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (g (F n))]
  have h10 : 2 * (n : ℝ) * (g t₁).im ≤ 2 * ((n : ℝ) + 1) * (g (F n)).im := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 (sub_nonneg.2 h5)]
  nlinarith [sq_nonneg (d / 4)]

end IGBlueprint.Lib.N27_1Fin
