import IGBlueprint.Lib.N27_5FinRecB
import IGBlueprint.Lib.N43_1FinPull

/-!
# Node 27.5: representations move with conformal charts

`ClMove k`: the conditional law of a stopped flow line given the local field moves with a conformal chart
(node 24.3 for the kernels `cl`). `ChartK`: this for all seeds and windows of a list; `ae_chartK`: it holds
almost surely. `ChartK.pull`, `ChartK.push`: representations `HitsK` move with the chart in both directions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N43_1Fin (RepF RepW New Pair Basis Conf Enum pullW contOn_atInfinity injOn_atInfinity
  trace_map_sub imW)

/-- **The conditional laws move with conformal charts.** For almost every field in the chart and every
physical field with the chart rule, almost sure statements on the sampled curves are exchanged, and the
curves stay in their closed windows. -/
def ClMove (k : ℝ) : Prop :=
  ∀ {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}, Conf D V F G A → ∀ {X : Window}, Greenian X → D ≤ X →
  ∀ {m : ℂ → ℝ}, Harmonic (points X) m → ∀ (c : ℝ) {z : ℂ} {w : Window × Window}, Pair (points D) w →
  z ∈ points w.1 → ∀ᵐ g ∂gffLaw X m, ∀ (U : Window) (h : Fld U), V ≤ U →
    restrictField w.2 g = pullAdd w.2 F (fun v => -chi k * A v) h →
    (∀ Q : Curve → Prop,
      ((∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g), Q e) →
        ∀ᵐ e ∂cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (restrictField (imW F w.2) h),
          Q (e.map (atInfinity G))) ∧
      ((∀ᵐ e ∂cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (restrictField (imW F w.2) h), Q e) →
        ∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g), Q (e.map (atInfinity F)))) ∧
    (∀ᵐ e ∂cl (.flow k 0 0) z c w.1 w.2 (restrictField w.2 g), e.trace ⊆ pt '' closure (points w.1)) ∧
    ∀ᵐ e ∂cl (.flow k 0 0) (F z) c (imW F w.1) (imW F w.2) (restrictField (imW F w.2) h),
      e.trace ⊆ pt '' closure (points (imW F w.1))

section Pull

variable {k c : ℝ} {D V U X : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {ι : Type} {w : ι → Window × Window}
  {N : Set ℂ} {q : ℕ → ℂ} {e : ℕ → ℕ}

/-- The transport of the conditional laws for a field `g` in the chart and a field `h` in the image. -/
structure ChartK (k c : ℝ) (D V : Window) (F G : ℂ → ℂ) (q : ℕ → ℂ) (e : ℕ → ℕ)
    (w : ι → Window × Window) {X U : Window} (g : Fld X) (h : Fld U) : Prop where
  back : ∀ n (i : {l // closure (points (w l).2) ⊆ points V}), q (e n) ∈ points (w i.1).1 →
    ∀ Q : Curve → Prop, (∀ᵐ s ∂cl (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1
      (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g), Q s) →
      ∀ᵐ s ∂cl (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2 (restrictField (w i.1).2 h),
        Q (s.map (atInfinity G))
  fwd : ∀ n (i : {l // closure (points (w l).2) ⊆ points V}), q (e n) ∈ points (w i.1).1 →
    ∀ Q : Curve → Prop, (∀ᵐ s ∂cl (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2
      (restrictField (w i.1).2 h), Q s) → ∀ᵐ s ∂cl (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1
      (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g), Q (s.map (atInfinity F))
  trD : ∀ n (i : {l // closure (points (w l).2) ⊆ points V}), q (e n) ∈ points (w i.1).1 →
    ∀ᵐ s ∂cl (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1
      (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g),
      s.trace ⊆ pt '' closure (points (pullW G w (points V) i).2)
  trV : ∀ n (i : {l // closure (points (w l).2) ⊆ points V}), q (e n) ∈ points (w i.1).1 →
    ∀ᵐ s ∂cl (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2 (restrictField (w i.1).2 h),
      s.trace ⊆ pt '' closure (points (w i.1).2)

/-- **All conditional laws of a list move with the chart.** -/
theorem ae_chartK [Countable ι] (hM : ClMove k) (C : Conf D V F G A) (hX : Greenian X) (hDX : D ≤ X)
    {m : ℂ → ℝ} (hm : Harmonic (points X) m) (c : ℝ) (hw : Basis N w) (hN : points V ⊆ N) :
    ∀ᵐ g ∂gffLaw X m, ∀ (U : Window) (h : Fld U), V ≤ U →
      (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D →
        restrictField O g = pullAdd O F (fun v => -chi k * A v) h) →
      ChartK k c D V F G q e w g h := by
  have hB := C.pull_basis hw hN
  have h1 : ∀ᵐ g ∂gffLaw X m, ∀ n (i : {l // closure (points (w l).2) ⊆ points V}),
      q (e n) ∈ points (w i.1).1 → (∀ (U : Window) (h : Fld U), V ≤ U →
      restrictField (pullW G w (points V) i).2 g =
        pullAdd (pullW G w (points V) i).2 F (fun v => -chi k * A v) h →
      (∀ Q : Curve → Prop,
        ((∀ᵐ s ∂cl (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1
          (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g), Q s) →
          ∀ᵐ s ∂cl (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2 (restrictField (w i.1).2 h),
            Q (s.map (atInfinity G))) ∧
        ((∀ᵐ s ∂cl (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2 (restrictField (w i.1).2 h), Q s) →
          ∀ᵐ s ∂cl (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1
          (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g), Q (s.map (atInfinity F)))) ∧
      (∀ᵐ s ∂cl (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1
        (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g),
        s.trace ⊆ pt '' closure (points (pullW G w (points V) i).1)) ∧
      ∀ᵐ s ∂cl (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2 (restrictField (w i.1).2 h),
        s.trace ⊆ pt '' closure (points (w i.1).1)) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hq : q (e n) ∈ points (w i.1).1
    · have hP := hw.pair i.1
      have s2 : points (w i.1).2 ⊆ points V := subset_closure.trans i.2
      have s1 : points (w i.1).1 ⊆ points V := (subset_closure.trans hP.ins.2).trans s2
      have hz : G (q (e n)) ∈ points (pullW G w (points V) i).1 := by
        show _ ∈ points (imW G (w i.1).1)
        rw [C.homeo.symm.points_imW s1]; exact ⟨_, hq, rfl⟩
      filter_upwards [hM C hX hDX hm c (hB.pair i) hz] with g g1 _ U h hU he
      have g3 := g1 U h hU he
      have r1 : imW F (pullW G w (points V) i).1 = (w i.1).1 := C.imW_imW s1
      have r2 : imW F (pullW G w (points V) i).2 = (w i.1).2 := C.imW_imW s2
      rw [r1, r2, C.inv.2 (s1 hq)] at g3
      exact g3
    · exact ae_of_all _ fun x hx => absurd hx hq
  filter_upwards [h1] with g hg U h hU he
  have h2 := fun n i hq => hg n i hq U h hU (he _ (hB.pair i).cpt (hB.pair i).sub)
  exact ⟨fun n i hq Q => ((h2 n i hq).1 Q).1, fun n i hq Q => ((h2 n i hq).1 Q).2,
    fun n i hq => (h2 n i hq).2.1.mono fun s hs =>
      hs.trans (image_mono ((hB.pair i).ins.2.trans subset_closure)),
    fun n i hq => (h2 n i hq).2.2.mono fun s hs =>
      hs.trans (image_mono ((hw.pair i.1).ins.2.trans subset_closure))⟩

variable {g : Fld X} {h : Fld U}

/-- **From the image to the chart.** -/
theorem ChartK.pull (H : ChartK k c D V F G q e w g h) (C : Conf D V F G A) (hw : Basis N w)
    (hN : points V ⊆ N) (he : Enum q (points V) e) {O D' : Set ℂ} {T : Curve} {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ points D) (hT : T.trace ⊆ pt '' K) (hD' : D' ⊆ points D)
    (hh : HitsK (.flow k 0 0) c q w h (F '' (O ∩ points D)) (F '' D') (T.map (atInfinity F))) :
    HitsK (.flow k 0 0) c (fun n => G (q (e n))) (pullW G w (points V)) g O D' T := by
  obtain ⟨j, l, h1, h2, h3⟩ := hh
  have hP := hw.pair l
  have hDV : F '' D' ⊆ points V := by rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hD' hu)
  have i2 : closure (points (w l).2) ⊆ points V := h2.trans hDV
  have s2 : points (w l).2 ⊆ points V := subset_closure.trans i2
  have s1 : points (w l).1 ⊆ points V := (subset_closure.trans hP.ins.2).trans s2
  obtain ⟨n, rfl⟩ := he.surj j (s1 h1)
  set i : {l // closure (points (w l).2) ⊆ points V} := ⟨l, i2⟩ with hi
  have hPi := (C.pull_basis hw hN).pair i
  have e2 : closure (points (pullW G w (points V) i).2) = G '' closure (points (w l).2) := by
    show closure (points (imW G (w l).2)) = _
    rw [C.homeo.symm.points_imW s2, C.homeo.symm.closure_image hP.cpt i2]
  refine ⟨n, i, ?_, ?_, fun h4 => h3 ?_⟩
  · show G (q (e n)) ∈ points (imW G (w l).1)
    rw [C.homeo.symm.points_imW s1]; exact ⟨_, h1, rfl⟩
  · rw [e2]; rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h2 hv
    rwa [C.inv.1 (hD' hu)]
  · filter_upwards [H.back n i h1 _ h4, H.trV n i h1] with s s1 s2 s3
    refine s1 ?_
    have hKi : IsCompact (F '' K) := hK.image_of_continuousOn (C.fd.continuousOn.mono hKD)
    have hKV : F '' K ⊆ points V := by rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hKD hu)
    set L : Set ℂ := F '' K ∪ closure (points (w l).2) with hLd
    have hL : IsCompact L := hKi.union hP.cpt
    have hLV : L ⊆ points V := union_subset hKV i2
    have t1 : (T.map (atInfinity F)).trace ⊆ pt '' L :=
      (trace_map_sub hK (C.fd.continuousOn.mono hKD) hT).trans (image_mono subset_union_left)
    have t2 : s.trace ⊆ pt '' L := s2.trans (image_mono subset_union_right)
    have h5 := RepF.map (O' := pt '' O) (hL.image OnePoint.continuous_coe)
      ((contOn_atInfinity V.isOpen C.gd.continuousOn).mono (image_mono hLV))
      ((injOn_atInfinity C.gi).mono (image_mono hLV)) ?_ t1 t2 s3
    · rwa [C.map_back hK hKD hT] at h5
    · rintro _ ⟨⟨a, ⟨u, hu, rfl⟩, rfl⟩, -⟩
      exact ⟨G (F u), by rw [C.inv.1 hu.2]; exact hu.1, rfl⟩

/-- **From the chart to the image.** -/
theorem ChartK.push (H : ChartK k c D V F G q e w g h) (C : Conf D V F G A) (hw : Basis N w)
    (hN : points V ⊆ N) (he : Enum q (points V) e) {O D' : Set ℂ} {T : Curve} {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ points D)
    (hT : T.trace ⊆ pt '' K) (hh : HitsK (.flow k 0 0) c (fun n => G (q (e n)))
      (pullW G w (points V)) g O D' T) :
    HitsK (.flow k 0 0) c q w h (F '' (O ∩ points D)) (F '' (D' ∩ points D))
      (T.map (atInfinity F)) := by
  obtain ⟨n, i, h1, h2, h3⟩ := hh
  have hP := hw.pair i.1
  have s2 : points (w i.1).2 ⊆ points V := subset_closure.trans i.2
  have s1 : points (w i.1).1 ⊆ points V := (subset_closure.trans hP.ins.2).trans s2
  have hPi := (C.pull_basis hw hN).pair i
  have hq : q (e n) ∈ points (w i.1).1 := by
    have h4 : G (q (e n)) ∈ points (imW G (w i.1).1) := h1
    rw [C.homeo.symm.points_imW s1] at h4
    obtain ⟨v, hv, h5⟩ := h4
    rwa [← C.gi (s1 hv) (he.mem n) h5]
  have e2 : closure (points (pullW G w (points V) i).2) = G '' closure (points (w i.1).2) := by
    show closure (points (imW G (w i.1).2)) = _
    rw [C.homeo.symm.points_imW s2, C.homeo.symm.closure_image hP.cpt i.2]
  refine ⟨e n, i.1, hq, fun v hv => ?_, fun h4 => h3 ?_⟩
  · refine ⟨G v, ⟨h2 (by rw [e2]; exact ⟨v, hv, rfl⟩), C.gmaps (i.2 hv)⟩, C.inv.2 (i.2 hv)⟩
  · filter_upwards [H.fwd n i hq _ h4, H.trD n i hq] with s t1 t2 t3
    refine t1 ?_
    have hL : IsCompact (K ∪ closure (points (pullW G w (points V) i).2)) := hK.union hPi.cpt
    have hLD : K ∪ closure (points (pullW G w (points V) i).2) ⊆ points D := union_subset hKD hPi.sub
    refine RepF.map (hL.image OnePoint.continuous_coe)
      ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hLD))
      ((injOn_atInfinity C.bij.injOn).mono (image_mono hLD)) ?_
      (hT.trans (image_mono subset_union_left)) (t2.trans (image_mono subset_union_right)) t3
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    obtain rfl : b = a := OnePoint.coe_injective hab
    exact ⟨F b, ⟨b, ⟨ha, hLD hb⟩, rfl⟩, rfl⟩

end Pull

/-- **Composition of representations given the field.** A represented curve is represented by every dense
list which represents the new stretches of the sampled curves. -/
theorem HitsK.comp {k c : ℝ} {ι ι₀ : Type} {q q₀ : ℕ → ℂ} {w : ι → Window × Window} {w₀ : ι₀ → Window × Window}
    {U : Window} {N : Set ℂ} {g : Fld U} {O D : Set ℂ} {T : Curve} (hOo : IsOpen O) (hDo : IsOpen D)
    (hDN : D ⊆ N) (hT : T.trace ⊆ pt '' D) (h : HitsK (.flow k 0 0) c q w g O D T)
    (H : ∀ j l, q j ∈ points (w l).1 → ∀ᵐ e ∂cl (.flow k 0 0) (q j) c (w l).1 (w l).2
      (restrictField (w l).2 g), NewK k c N q₀ w₀ g e) : HitsK (.flow k 0 0) c q₀ w₀ g O D T := by
  obtain ⟨j, l, h1, -, h3⟩ := h
  have h4 : ∃ᵐ e ∂cl (.flow k 0 0) (q j) c (w l).1 (w l).2 (restrictField (w l).2 g),
      RepF (pt '' O) T e := h3
  obtain ⟨e, h5, h6⟩ := (h4.and_eventually (H j l h1)).exists
  obtain ⟨t, t', b1, b2, b3, b4, b5, b6, b7⟩ := repF_comp h5
  obtain ⟨j', l', c1, c2, c3⟩ := h6 t t' b1 b2 b3 b5 O D hOo hDo b4 (b6.trans hT) hDN
  exact ⟨j', l', c1, c2, fun h8 => c3 (h8.mono fun s hs hs' => hs (b7 s hs'))⟩

end IGBlueprint.Lib.N27_5Fin
