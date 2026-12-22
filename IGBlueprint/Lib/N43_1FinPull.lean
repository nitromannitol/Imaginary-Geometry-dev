import IGBlueprint.Lib.N43_1FinLoc
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N19_2

/-!
# Node 43.1: representations move with charts

A list of seeds and a basis of windows of the image domain are pulled back into the chart domain
(`Enum`, `pullW`). `ae_chart`: almost surely every code of the pulled back lists goes to the code of the
original lists. `ChartOk.push`: a curve which is represented (`RepW`) in the chart is represented in the
image; `ChartOk.pull`: a representation (`RepF`) in the image goes back to the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-- `e` lists the indices of the seeds in `S`. -/
structure Enum (q : ℕ → ℂ) (S : Set ℂ) (e : ℕ → ℕ) : Prop where
  mem : ∀ n, q (e n) ∈ S
  surj : ∀ j, q j ∈ S → ∃ n, e n = j

theorem exists_enum {q : ℕ → ℂ} {S : Set ℂ} (h : ∃ j, q j ∈ S) : ∃ e, Enum q S e := by
  have hne : Nonempty {j // q j ∈ S} := ⟨⟨_, h.choose_spec⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {j // q j ∈ S}
  exact ⟨fun n => (e n).1, fun n => (e n).2, fun j hj => (he ⟨j, hj⟩).imp fun n hn => by rw [hn]⟩

theorem exists_enum_dense {q : ℕ → ℂ} {U : Window} (hq : denseList U q) {V : Window} (hV : V ≤ U)
    (hne : (points V).Nonempty) : ∃ e, Enum q (points V) e := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, ⟨j, rfl⟩⟩ := mem_closure_iff.1 (hq.2 (hV hx)) (points V) V.isOpen hx
  exact exists_enum ⟨j, hy⟩

/-- The pairs of a list inside the open set `S`, moved by `G`. -/
def pullW {ι : Type} (G : ℂ → ℂ) (w : ι → Window × Window) (S : Set ℂ)
    (i : {l // closure (points (w l).2) ⊆ S}) : Window × Window :=
  (imW G (w i.1).1, imW G (w i.1).2)

section Pull

variable {D V U : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {ι : Type} {w : ι → Window × Window} {N : Set ℂ}

theorem Conf.pull_basis (C : Conf D V F G A) (hw : Basis N w) (hN : points V ⊆ N) :
    Basis (points D) (pullW G w (points V)) := C.homeo.symm.basis (hw.sub hN)

theorem Conf.pull_dense (C : Conf D V F G A) {q : ℕ → ℂ} (hq : denseList U q) (hV : V ≤ U) {e : ℕ → ℕ}
    (he : Enum q (points V) e) : denseList D fun n => G (q (e n)) := by
  refine ⟨?_, fun x hx => mem_closure_iff.2 fun O hO hxO => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact C.gmaps (he.mem n)
  · have h1 : IsOpen (F '' (O ∩ points D)) := C.homeo.isOpen inter_subset_right (hO.inter D.isOpen)
    have h2 : F x ∈ F '' (O ∩ points D) := ⟨x, ⟨hxO, hx⟩, rfl⟩
    obtain ⟨y, hy, ⟨j, rfl⟩⟩ := mem_closure_iff.1 (hq.2 (hV (C.bij.mapsTo hx))) _ h1 h2
    obtain ⟨u, hu, hju⟩ := hy
    obtain ⟨n, rfl⟩ := he.surj j (by rw [← hju]; exact C.bij.mapsTo hu.2)
    exact ⟨G (q (e n)), by rw [← hju, C.inv.1 hu.2]; exact hu.1, ⟨n, rfl⟩⟩

theorem Conf.imW_imW (C : Conf D V F G A) {W : Window} (hW : points W ⊆ points V) :
    imW F (imW G W) = W := by
  have h1 := C.homeo.symm.points_imW hW
  have h2 : points (imW G W) ⊆ points D := by
    rw [h1]; rintro _ ⟨v, hv, rfl⟩; exact C.gmaps (hW hv)
  refine TopologicalSpace.Opens.ext ?_
  show points (imW F (imW G W)) = points W
  rw [C.homeo.points_imW h2, h1, image_image]
  exact (image_congr fun v hv => C.inv.2 (hW hv)).trans (image_id _)

/-- The code identities of a field `g` in the chart and a field `h` in the image domain. -/
structure ChartOk (k c : ℝ) (D V : Window) (F G : ℂ → ℂ) (q : ℕ → ℂ) (e : ℕ → ℕ)
    (w : ι → Window × Window) {X U : Window} (g : Fld X) (h : Fld U) : Prop where
  eq : ∀ n (i : {l // closure (points (w l).2) ⊆ points V}), q (e n) ∈ points (w i.1).1 →
    (codeO (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1 (pullW G w (points V) i).2
      (restrictField (pullW G w (points V) i).2 g)).map (atInfinity F) =
        codeO (.flow k 0 0) (q (e n)) c (w i.1).1 (w i.1).2 (restrictField (w i.1).2 h)
  tr : ∀ n (i : {l // closure (points (w l).2) ⊆ points V}), q (e n) ∈ points (w i.1).1 →
    (codeO (.flow k 0 0) (G (q (e n))) c (pullW G w (points V) i).1 (pullW G w (points V) i).2
      (restrictField (pullW G w (points V) i).2 g)).trace ⊆ pt '' closure (points (pullW G w (points V) i).2)

end Pull

/-- The code of a seed stays in the closure of its window. -/
theorem ae_trace {k : ℝ} (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) {X : Window}
    (hX : Greenian X) (hXt : X ≠ ⊤) (hXc : IsConnected (points X)) {m : ℂ → ℝ}
    (hm : Harmonic (points X) m) (θ : ℝ) {z : ℂ} {w : Window × Window} (hw : Pair (points X) w)
    (hz : z ∈ points w.1) :
    ∀ᵐ g ∂gffLaw X m, (codeO (.flow k 0 0) z (θ * (Seed.flow k 0 0).σ) w.1 w.2
      (restrictField w.2 g)).trace ⊆ pt '' closure (points w.1) := by
  have hzX : z ∈ points X := hw.sub (subset_closure (hw.ins.2 (subset_closure hz)))
  obtain ⟨Λ, hO, -⟩ := exists_familyM N22_1Fin.n22_1_of hk hX hXt hXc (fun _ => z) (fun _ => hzX) θ hm
  have hprob : IsProbabilityMeasure Λ := hO.2.2.1
  rw [← fst_law hXt hO]
  refine N27_3Fin.ae_map_of_ae measurable_fst ?_
  filter_upwards [code_sample (N26_1Fin.flow_good k hk) hF hO.2.1 (hO.2.2.2.2.1 0) (W := w.1) (O := w.2)
    hz hw.c1 hw.c2 hw.ins (hw.inside subset_rfl)] with x ⟨T, _, h1, _, h2, h3⟩
  have h4 : codeO (.flow k 0 0) z (θ * (Seed.flow k 0 0).σ) w.1 w.2 (restrictField w.2 x.1) = h2.crv := h3
  rw [h4, Trk.trace_crv]
  refine image_mono (insert_subset (subset_closure hz) ?_)
  rw [← closure_Iio]
  have hc : closure (Iio T) ⊆ Iic T := closure_minimal Iio_subset_Iic_self isClosed_Iic
  refine ((h2.cont.mono hc).image_closure).trans (closure_mono ?_)
  rintro _ ⟨t, ht, rfl⟩; exact h1 t ht

section Law

variable {k : ℝ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {ι : Type} [Countable ι]
  {w : ι → Window × Window} {N : Set ℂ}

/-- **All codes move with the chart.** -/
theorem ae_chart (hk : flowing k) (hF : ∃ F, PlaneVersion (.flow k 0 0) F) (C : Conf D V F G A)
    {X : Window} (hX : Greenian X) (hXt : X ≠ ⊤) (hXc : IsConnected (points X)) (hDX : D ≤ X)
    {m : ℂ → ℝ} (hm : Harmonic (points X) m) (θ : ℝ) (hw : Basis N w) (hN : points V ⊆ N) {q : ℕ → ℂ}
    {e : ℕ → ℕ} :
    ∀ᵐ g ∂gffLaw X m, ∀ (U : Window) (h : Fld U), V ≤ U →
      (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D →
        restrictField O g = pullAdd O F (fun v => -chi k * A v) h) →
      ChartOk k (θ * (Seed.flow k 0 0).σ) D V F G q e w g h := by
  have hB := C.pull_basis hw hN
  have h1 : ∀ᵐ g ∂gffLaw X m, ∀ n (i : {l // closure (points (w l).2) ⊆ points V}),
      q (e n) ∈ points (w i.1).1 → (∀ (U : Window) (h : Fld U), V ≤ U →
      restrictField (pullW G w (points V) i).2 g =
        pullAdd (pullW G w (points V) i).2 F (fun v => -chi k * A v) h →
      (codeO (.flow k 0 0) (G (q (e n))) (θ * (Seed.flow k 0 0).σ) (pullW G w (points V) i).1
        (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g)).map (atInfinity F) =
        codeO (.flow k 0 0) (q (e n)) (θ * (Seed.flow k 0 0).σ) (w i.1).1 (w i.1).2
          (restrictField (w i.1).2 h)) ∧
      (codeO (.flow k 0 0) (G (q (e n))) (θ * (Seed.flow k 0 0).σ) (pullW G w (points V) i).1
        (pullW G w (points V) i).2 (restrictField (pullW G w (points V) i).2 g)).trace ⊆
          pt '' closure (points (pullW G w (points V) i).2) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hq : q (e n) ∈ points (w i.1).1
    · have hP := hw.pair i.1
      have s2 : points (w i.1).2 ⊆ points V := subset_closure.trans i.2
      have s1 : points (w i.1).1 ⊆ points V := (subset_closure.trans hP.ins.2).trans s2
      have hPi := hB.pair i
      have hz : G (q (e n)) ∈ points (pullW G w (points V) i).1 := by
        show _ ∈ points (imW G (w i.1).1)
        rw [C.homeo.symm.points_imW s1]; exact ⟨_, hq, rfl⟩
      filter_upwards [code_loc hk hF C hX hDX hm (θ * (Seed.flow k 0 0).σ) hPi hz,
        ae_trace hk hF hX hXt hXc hm θ (hPi.mono (hPi.sub.trans hDX)) hz] with g g1 g2 _
      refine ⟨fun U h hU he => ?_, g2.trans (image_mono (hPi.ins.2.trans subset_closure))⟩
      have g3 := g1 U h hU he
      have r1 : imW F (pullW G w (points V) i).1 = (w i.1).1 := C.imW_imW s1
      have r2 : imW F (pullW G w (points V) i).2 = (w i.1).2 := C.imW_imW s2
      rw [r1, r2, C.inv.2 (s1 hq)] at g3
      exact g3
    · exact ae_of_all _ fun x hx => absurd hx hq
  filter_upwards [h1] with g hg U h hU he
  exact ⟨fun n i hq => (hg n i hq).1 U h hU (he _ (hB.pair i).cpt (hB.pair i).sub),
    fun n i hq => (hg n i hq).2⟩

end Law

section Move

variable {k c : ℝ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {ι : Type} {w : ι → Window × Window}
  {N : Set ℂ} {q : ℕ → ℂ} {e : ℕ → ℕ} {X U : Window} {g : Fld X} {h : Fld U}

theorem injOn_atInfinity {f : ℂ → ℂ} {S : Set ℂ} (hf : InjOn f S) : InjOn (atInfinity f) (pt '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact congrArg pt (hf ha hb (OnePoint.coe_injective hab))

theorem maps_atInfinity (f : ℂ → ℂ) (S : Set ℂ) : MapsTo (atInfinity f) (pt '' S) (pt '' (f '' S)) := by
  rintro _ ⟨a, ha, rfl⟩; exact ⟨f a, ⟨a, ha, rfl⟩, rfl⟩

theorem trace_map_sub {f : ℂ → ℂ} {L : Set ℂ} (hL : IsCompact L) (hf : ContinuousOn f L) {T : Curve}
    (hT : T.trace ⊆ pt '' L) : (T.map (atInfinity f)).trace ⊆ pt '' (f '' L) := by
  have hLp : IsCompact (pt '' L) := hL.image OnePoint.continuous_coe
  have hg : ContinuousOn (atInfinity f) (pt '' L) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousOn (fun p : Sph => atInfinity f p) (pt '' L) := by
      refine (Topology.IsInducing.continuousOn_image_iff (f := pt)
        OnePoint.isOpenEmbedding_coe.isInducing).2 ?_
      exact OnePoint.continuous_coe.comp_continuousOn hf
    exact h1 _ ⟨w, hw, rfl⟩
  rw [N17_2Chart.map_eq hLp hT hg, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  rw [N17_2Chart.comp_apply]
  exact maps_atInfinity f L (hT (N17_2Chart.rep_mem_trace T u))

/-- Going to the image and back. -/
theorem Conf.map_back (C : Conf D V F G A) {T : Curve} {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ points D) (hT : T.trace ⊆ pt '' K) :
    (T.map (atInfinity F)).map (atInfinity G) = T := by
  have hKi : IsCompact (F '' K) := hK.image_of_continuousOn (C.fd.continuousOn.mono hKD)
  have hKV : F '' K ⊆ points V := by rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hKD hu)
  rw [N17_2Chart.map_map (hK.image OnePoint.continuous_coe) (hKi.image OnePoint.continuous_coe) hT
    ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hKD)) (maps_atInfinity F K)
    ((contOn_atInfinity V.isOpen C.gd.continuousOn).mono (image_mono hKV)),
    N17_2Chart.map_congr (g := id) hT ?_, N1_1.map_id]
  rintro _ ⟨u, hu, rfl⟩
  show pt (G (F u)) = pt u
  rw [C.inv.1 (hKD hu)]

/-- **From the chart to the image.** -/
theorem ChartOk.push (H : ChartOk k c D V F G q e w g h) (C : Conf D V F G A) (hw : Basis N w)
    (hN : points V ⊆ N) (he : Enum q (points V) e) {O D' : Set ℂ} {T : Curve} {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ points D)
    (hT : T.trace ⊆ pt '' K) (hh : Hits RepW (.flow k 0 0) c (fun n => G (q (e n)))
      (pullW G w (points V)) g O D' T) :
    Hits RepW (.flow k 0 0) c q w h (F '' (O ∩ points D)) (F '' (D' ∩ points D))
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
  refine ⟨e n, i.1, hq, fun v hv => ?_, ?_⟩
  · refine ⟨G v, ⟨h2 (by rw [e2]; exact ⟨v, hv, rfl⟩), C.gmaps (i.2 hv)⟩, C.inv.2 (i.2 hv)⟩
  · rw [← H.eq n i hq]
    have hL : IsCompact (K ∪ closure (points (pullW G w (points V) i).2)) := hK.union hPi.cpt
    have hLD : K ∪ closure (points (pullW G w (points V) i).2) ⊆ points D := union_subset hKD hPi.sub
    refine RepW.map (hL.image OnePoint.continuous_coe)
      ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hLD))
      ((injOn_atInfinity C.bij.injOn).mono (image_mono hLD)) ?_
      (hT.trans (image_mono subset_union_left)) ((H.tr n i hq).trans (image_mono subset_union_right)) h3
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    obtain rfl : b = a := OnePoint.coe_injective hab
    exact ⟨F b, ⟨b, ⟨ha, hLD hb⟩, rfl⟩, rfl⟩

/-- **From the image to the chart.** -/
theorem ChartOk.pull (H : ChartOk k c D V F G q e w g h) (C : Conf D V F G A) (hw : Basis N w)
    (hN : points V ⊆ N) (he : Enum q (points V) e) {O D' : Set ℂ} {T : Curve} {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ points D) (hT : T.trace ⊆ pt '' K) (hD' : D' ⊆ points D)
    (hh : Hits RepF (.flow k 0 0) c q w h (F '' (O ∩ points D)) (F '' D') (T.map (atInfinity F))) :
    Hits RepF (.flow k 0 0) c (fun n => G (q (e n))) (pullW G w (points V)) g O D' T := by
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
  refine ⟨n, i, ?_, ?_, ?_⟩
  · show G (q (e n)) ∈ points (imW G (w l).1)
    rw [C.homeo.symm.points_imW s1]; exact ⟨_, h1, rfl⟩
  · rw [e2]; rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h2 hv
    rwa [C.inv.1 (hD' hu)]
  · rw [← H.eq n i h1] at h3
    set L : Set ℂ := K ∪ closure (points (pullW G w (points V) i).2) with hLd
    have hL : IsCompact L := hK.union hPi.cpt
    have hLD : L ⊆ points D := union_subset hKD hPi.sub
    have hLi : IsCompact (F '' L) := hL.image_of_continuousOn (C.fd.continuousOn.mono hLD)
    have hLV : F '' L ⊆ points V := by rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hLD hu)
    have t1 : T.trace ⊆ pt '' L := hT.trans (image_mono subset_union_left)
    have t2 := (H.tr n i h1).trans (image_mono (f := pt) (subset_union_right (s := K)))
    have r1 := trace_map_sub (f := F) hL (C.fd.continuousOn.mono hLD) t1
    have r2 := trace_map_sub (f := F) hL (C.fd.continuousOn.mono hLD) t2
    have h4 := RepF.map (O' := pt '' O) (hLi.image OnePoint.continuous_coe)
      ((contOn_atInfinity V.isOpen C.gd.continuousOn).mono (image_mono hLV))
      ((injOn_atInfinity C.gi).mono (image_mono hLV)) ?_ r1 r2 h3
    · rwa [C.map_back hL hLD t1, C.map_back hL hLD t2] at h4
    · rintro _ ⟨⟨a, ⟨u, hu, rfl⟩, rfl⟩, -⟩
      exact ⟨G (F u), by rw [C.inv.1 hu.2]; exact hu.1, rfl⟩

end Move

end IGBlueprint.Lib.N43_1Fin
