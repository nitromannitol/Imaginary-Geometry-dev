import IGBlueprint.Lib.N62_6FinRid
import IGBlueprint.Lib.N43_1FinExt
import IGBlueprint.Lib.N43_4FinPrC

/-!
# Node 62.6: rides in a chart

`Rcv`: fresh arcs of the rays of a list are read from a second dense list, in every open set (short helpers). `ride_chart`: let `F` carry the
part `D` of the half-plane to `V`, and let the field `g` be the field `h` in the coordinates `F` on `D`. A curve which rides on the rays of `h` in
`V` rides in the coordinates of `D` on rays of `g`. The seeds of these rays depend only on the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Trk Conf Enum Hits RepF RepW ratW ratW_basis codeO pullW ChartOk half_greenian)
open IGBlueprint.Lib.N28_2Fin (Fol arc arc_eq LocArc low_alive)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv frozen28_3)

local notation "𝕀" => unitInterval

variable {k θ : ℝ} {b b' : Steps} {d q : ℕ → ℂ} {h : HField}

/-- Fresh arcs of the rays from `d` are represented by codes from the seeds `q`, in every open set. -/
def Rcv (k θ : ℝ) (b : Steps) (d q : ℕ → ℂ) (h : HField) : Prop :=
  ∀ j r v, r < v → v ∈ Lv k θ b (d j) h → (∀ s ∈ Icc r v, ∀ u < s, Xr k θ b (d j) h u ≠ Xr k θ b (d j) h s) →
    ∀ O V : Set ℂ, IsOpen O → IsOpen V → Xr k θ b (d j) h r ∈ O → Xr k θ b (d j) h '' Icc r v ⊆ V → V ⊆ points hWin →
      Hits RepF (.flow k 0 0) (θ * (Seed.flow k 0 0).σ) q (ratW (points hWin)) h O V (arc (Xr k θ b (d j) h) r v)

theorem ae_rcv (hk : flowing k) (hb : b.valid) (hd : ∀ i, d i ∈ H) (hq : denseList hWin q) (θ : ℝ) : ∀ᵐ h ∂b.law, Rcv k θ b d q h := by
  refine ae_all_iff.2 fun j => ?_
  set z : ℕ → ℂ := fun n => Nat.casesOn n (d j) q with hz
  have hzH : ∀ i, z i ∈ H := fun i => by
    cases i with
    | zero => exact hd j
    | succ n => exact hq.1 ⟨n, rfl⟩
  filter_upwards [N43_1Fin.ae_receiver (N47_2Fin.Pie.shortHelpers hk) (N43_1Fin.version_of frozen28_3 hk) (QC.ordinary_half hk hb hzH θ)
    (show denseList hWin fun i => z (i + 1) from hq) (ratW_basis (points hWin))] with h ⟨h1, _, h2⟩ r v hrv hv hn O V hO hV hr hrv' hVU
  exact h2 r v (N43_1Fin.fresh_of_unseen h1 hrv hv fun s hs x hx e => absurd e (hn s hs x hx)) O V hO hV hr hrv' hVU

theorem LocArc.comp {β : ℝ → ℂ} {G : ℂ → ℂ} {t : ℝ} {V : Set ℂ} (h : LocArc β t) (hV : IsOpen V) (ht : β t ∈ V) (hc : ContinuousOn G V) (hi : InjOn G V) :
    LocArc (fun s => G (β s)) t := by
  obtain ⟨d, hd, h1, h2⟩ := h
  have h3 : ContinuousAt β t := h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨e, he, h4⟩ := Metric.mem_nhds_iff.1 (h3.preimage_mem_nhds (hV.mem_nhds ht))
  rw [Real.ball_eq_Ioo] at h4
  have hs : Icc (t - min d (e / 2)) (t + min d (e / 2)) ⊆ Icc (t - d) (t + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (e / 2)]) (by linarith [min_le_left d (e / 2)])
  have hm : MapsTo β (Icc (t - min d (e / 2)) (t + min d (e / 2))) V := fun s hs => h4
    ⟨by linarith [hs.1, min_le_right d (e / 2)], by linarith [hs.2, min_le_right d (e / 2)]⟩
  exact ⟨min d (e / 2), lt_min hd (by linarith), hc.comp (h1.mono hs) hm, fun x hx y hy e => h2 (hs hx) (hs hy) (hi (hm hx) (hm hy) e)⟩

variable {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {e : ℕ → ℕ}

/-- **Rides in a chart.** -/
theorem ride_chart (hk : flowing k) (hb' : b'.valid) (C : Conf D V F G A) (hD : D ≤ hWin) (hV : V ≤ hWin) (he : Enum q (points V) e) :
    ∀ᵐ g ∂b'.law, ∀ h : HField, (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D →
        restrictField O g = pullAdd O F (fun v => -chi k * A v) h) → ∀ (b : Steps) (d : ℕ → ℂ), Rcv k θ b d q h →
      (∀ i, N28_2Fin.Fine (around hWin (d i)) (halfRay k θ b (d i) h)) → ∀ (α : ℝ → ℂ) (j : ℕ) (u τ : ℝ),
        Ride α (Xr k θ b (d j) h) (Lv k θ b (d j) h) u τ → α u ∈ points V →
          ∃ n, ∃ τ' ∈ Lv k θ b' (G (q (e n))) g, Germ (fun s => G (α s)) (Xr k θ b' (G (q (e n))) g) u τ' := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hw := ratW_basis (points hWin)
  have hHm : Harmonic (points hWin) b'.mean := (N25_6Fin.mean_spec hb').1
  have f1 : ∀ᵐ g ∂b'.law, _ := N43_1Fin.ae_chart hk (N43_1Fin.version_of frozen28_3 hk) C hHG hHt hHc hD hHm θ hw hV (q := q) (e := e)
  have hG : ∀ n, G (q (e n)) ∈ H := fun n => hD (C.gmaps (he.mem n))
  have f2 := ae_all_iff.2 fun n => N43_4Fin.ae_reads (θ := θ) hk hb' (hG n) fun i => ((C.pull_basis hw hV).pair i).mono (((C.pull_basis hw hV).pair i).sub.trans hD)
  filter_upwards [f1, f2, ae_fine (θ := θ) hk hb' hG] with g g1 g2 g3 h hh b d hR hf α j u τ hr hu
  have hch := g1 hWin h hV hh
  set β := Xr k θ b (d j) h with hβ
  obtain ⟨ε, hε, σ, rfl, hσ, hfr⟩ := hr
  have hP := N43_2Fin.path_of_fine (hf j)
  -- a stretch in `V`
  have hβc : ∀ s ∈ Icc (u - ε) (u + ε), ContinuousAt β (σ s) := fun s hs => (hP.cont _ (hfr s hs).1).continuousAt (hP.op.mem_nhds (hfr s hs).1)
  have hαc : ContinuousOn α (Icc (u - ε) (u + ε)) := by
    have h1 : ContinuousOn (fun s => β (σ s)) (Icc (u - ε) (u + ε)) := fun s hs => (hβc s hs).comp_continuousWithinAt (hσ.cont s hs)
    exact h1.congr fun s hs => (hσ.pos s hs).symm
  obtain ⟨δ, hδ, hδε, hδV⟩ : ∃ δ > 0, δ ≤ ε ∧ MapsTo α (Icc (u - δ) (u + δ)) (points V) := by
    have h1 := (hαc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).preimage_mem_nhds (V.isOpen.mem_nhds hu)
    obtain ⟨e, he, h4⟩ := Metric.mem_nhds_iff.1 h1
    rw [Real.ball_eq_Ioo] at h4
    exact ⟨min ε (e / 2), lt_min hε (by linarith), min_le_left _ _, fun s hs => h4
      ⟨by linarith [hs.1, min_le_right ε (e / 2)], by linarith [hs.2, min_le_right ε (e / 2)]⟩⟩
  have hsub : Icc (u - δ) (u + δ) ⊆ Icc (u - ε) (u + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have mem : ∀ {s}, u - δ ≤ s → s ≤ u + δ → s ∈ Icc (u - ε) (u + ε) := fun h1 h2 => hsub ⟨h1, h2⟩
  set r := σ (u - δ) with hr
  set v := σ (u + δ) with hv
  set m := σ (u - δ / 2) with hm
  have e1 : r < m := hσ.mono (mem le_rfl (by linarith)) (mem (by linarith) (by linarith)) (by linarith)
  have e2 : m < σ u := hσ.mono (mem (by linarith) (by linarith)) (mem (by linarith) (by linarith)) (by linarith)
  have e3 : σ u < v := hσ.mono (mem (by linarith) (by linarith)) (mem (by linarith) le_rfl) (by linarith)
  have hrv : r < v := e1.trans (e2.trans e3)
  have hsurj : ∀ s ∈ Icc r v, ∃ x ∈ Icc (u - δ) (u + δ), σ x = s := fun s hs =>
    intermediate_value_Icc (by linarith) (hσ.cont.mono hsub) hs
  have hL : ∀ s ∈ Icc r v, s ∈ Lv k θ b (d j) h := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := hsurj s hs; exact (hfr x (hsub hx)).1
  have hunseen : ∀ s ∈ Icc r v, ∀ x < s, β x ≠ β s := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := hsurj s hs; exact (hfr x (hsub hx)).2
  have hβi : InjOn β (Icc r v) := fun x hx y hy hxy => by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd hxy (hunseen y hy x h1)
    · exact h1
    · exact absurd hxy.symm (hunseen x hx y h1)
  have hβcI : ContinuousOn β (Icc r v) := hP.cont.mono hL
  have hβV : ∀ s ∈ Icc r v, β s ∈ points V := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := hsurj s hs; rw [hσ.pos x (hsub hx)]; exact hδV hx
  -- the helper
  set K := G '' (β '' Icc r v) with hK
  have hKc : IsCompact K := (isCompact_Icc.image_of_continuousOn hβcI).image_of_continuousOn (C.gd.continuousOn.mono (by rintro _ ⟨s, hs, rfl⟩; exact hβV s hs))
  have hKD : K ⊆ points D := by rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact C.gmaps (hβV s hs)
  set M := β '' Icc m v with hM
  have hMc : IsClosed M := (isCompact_Icc.image_of_continuousOn (hβcI.mono (Icc_subset_Icc_left e1.le))).isClosed
  set O : Set ℂ := points D ∩ F ⁻¹' Mᶜ with hO
  have hFO : F '' (O ∩ points D) = points V ∩ Mᶜ := by
    ext x; constructor
    · rintro ⟨y, ⟨hy, -⟩, rfl⟩; exact ⟨C.bij.mapsTo hy.1, hy.2⟩
    · rintro ⟨hx, hx'⟩
      have e4 : F (G x) = x := C.inv.2 hx
      exact ⟨G x, ⟨⟨C.gmaps hx, by show F (G x) ∈ Mᶜ; rwa [e4]⟩, C.gmaps hx⟩, e4⟩
  have hFD : F '' points D = points V := C.bij.image_eq
  have hgc : ContinuousOn (fun s => G (β s)) (Icc r v) := C.gd.continuousOn.comp hβcI hβV
  have hmap : (arc (fun s => G (β s)) r v).map (atInfinity F) = arc β r v := by
    rw [N43_1Fin.map_arc hrv.le hgc (C.fd.continuousOn.mono (by rintro _ ⟨s, hs, rfl⟩; exact C.gmaps (hβV s hs)))]
    exact N43_1Fin.arc_congr hrv.le fun s hs => C.inv.2 (hβV s hs)
  have h1 := hR j r v hrv (hL v ⟨hrv.le, le_rfl⟩) hunseen (points V ∩ Mᶜ) (points V) (V.isOpen.inter hMc.isOpen_compl) V.isOpen
    ⟨hβV r ⟨le_rfl, hrv.le⟩, fun ⟨s, hs, h2⟩ => hunseen s ⟨e1.le.trans hs.1, hs.2⟩ r (e1.trans_le hs.1) h2.symm⟩
    (by rintro _ ⟨s, hs, rfl⟩; exact hβV s hs) hV
  have htr : (arc (fun s => G (β s)) r v).trace ⊆ pt '' K := by
    rw [N43_1Fin.trace_arc hrv.le hgc]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
  rw [← hmap, ← hFO, ← hFD] at h1
  obtain ⟨n, i, i1, -, i3⟩ := hch.pull C hw hV he hKc hKD htr subset_rfl h1
  obtain ⟨T, hT, -, -, hc, hcT⟩ := g2 n i i1
  replace i3 := i3.toW
  rw [show codeO (.flow k 0 0) (G (q (e n))) (θ * (Seed.flow k 0 0).σ) (pullW G (ratW (points hWin)) (points V) i).1
    (pullW G (ratW (points hWin)) (points V) i).2 (restrictField (pullW G (ratW (points hWin)) (points V) i).2 g) = hc.crv from hcT, arc_eq hrv.le hgc] at i3
  set p := N27_3Fin.arcRaw (fun s => G (β s)) r v hrv.le hgc with hp
  have hvr : 0 < v - r := sub_pos.2 hrv
  have hlin : ∀ x ∈ 𝕀, r + (v - r) * x ∈ Icc r v := fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hex : ∀ x ∈ 𝕀, N43_1Fin.ex p x = pt (G (β (r + (v - r) * x))) := fun x hx => N43_1Fin.ex_coe p ⟨x, hx⟩
  have hGβi : InjOn (fun s => G (β s)) (Icc r v) := fun x hx y hy hxy => hβi hx hy (C.gi (hβV x hx) (hβV y hy) hxy)
  have hpi : InjOn (N43_1Fin.ex p) 𝕀 := fun x hx y hy hxy => by
    rw [hex x hx, hex y hy] at hxy
    exact mul_left_cancel₀ hvr.ne' (add_left_cancel (hGβi (hlin x hx) (hlin y hy) (OnePoint.coe_injective hxy)))
  obtain ⟨s, hs, hsO, c, c1, -, c3, c4⟩ := N43_1Fin.piece hpi i3
  have hsI : s ∈ 𝕀 := Ioo_subset_Icc_self hs
  set s' := r + (v - r) * s with hs'
  have hs'I : s' ∈ Icc r v := hlin s hsI
  have hs'v : s' < v := by rw [hs']; nlinarith [hs.2]
  have hs'm : s' < m := by
    by_contra hcon
    rw [hex s hsI] at hsO
    obtain ⟨x, hx, h2⟩ := hsO
    have h3 : x = G (β s') := OnePoint.coe_injective h2
    refine hx.2 ?_
    rw [h3, C.inv.2 (hβV s' hs'I)]
    exact ⟨s', ⟨not_lt.1 hcon, hs'I.2⟩, rfl⟩
  have harc : Curve.ofRaw (CurveMeas.partOf p s 1) = arc (fun s => G (β s)) s' v := by
    refine (N1_2.ofFun_eq_ofRaw (q := CurveMeas.partOf p s 1) fun x => ?_).symm
    refine Eq.trans (N43_1Fin.ex_coe (CurveMeas.partOf p s 1) x).symm ?_
    rw [N43_1Fin.ex_partOf p x.2, hex _ ⟨by nlinarith [x.2.1, hs.1, hs.2], by nlinarith [x.2.2, hs.2]⟩]
    congr 3; rw [hs']; ring
  have h2 := c4 1 ⟨hs.2, le_rfl⟩
  rw [harc] at h2
  have hsv' : ContinuousOn (fun s => G (β s)) (Icc s' v) := hgc.mono (Icc_subset_Icc_left hs'I.1)
  have hst : (arc (fun s => G (β s)) s' v).start = pt (G (β s')) := by
    rw [arc_eq hs'v.le hsv', N4_3Rep.start_ofRaw]
    show pt (G (β (s' + (v - s') * ((0 : 𝕀) : ℝ)))) = _
    simp
  have hfi : (arc (fun s => G (β s)) s' v).finish = pt (G (β v)) := by
    rw [arc_eq hs'v.le hsv', N4_3Rep.finish_ofRaw]
    show pt (G (β (s' + (v - s') * ((1 : 𝕀) : ℝ)))) = _
    simp
  obtain ⟨t, w, htw, hwT, h3⟩ := N43_2Fin.exists_arc hc (N43_2Fin.moves c1) (by rw [c3, hst, hex s hsI])
    (by rw [hst, hfi]; exact fun h4 => hs'v.ne (hGβi hs'I ⟨hrv.le, le_rfl⟩ (OnePoint.coe_injective h4))) h2
  have hwL : w ∈ Lv k θ b' (G (q (e n))) g := low_alive hT hwT
  obtain ⟨ς, -, k2, k3⟩ := N28_4Fin.fol_of_piece hs'v htw
    (fun x hx => LocArc.comp (N43_2Fin.locArc_of_fine (hf j) x (hL x ⟨hs'I.1.trans hx.1, hx.2⟩)) V.isOpen (hβV x ⟨hs'I.1.trans hx.1, hx.2⟩) C.gd.continuousOn C.gi)
    (fun x hx => N43_2Fin.locArc_of_fine (g3 n) x (low_alive hwL hx.2)) h3
  have hτI : σ u ∈ Icc s' v := ⟨(hs'm.trans e2).le, e3.le⟩
  refine ⟨n, ς (σ u), low_alive hwL (k2 ▸ k3.mono.monotoneOn hτI ⟨hs'v.le, le_rfl⟩ hτI.2), ?_⟩
  have g4 : Germ (fun s => G (α s)) (fun s => G (β s)) u (σ u) := ⟨ε, hε, σ, rfl, hσ.cont, hσ.mono, fun x hx => congrArg G (hσ.pos x hx)⟩
  refine g4.trans ⟨min (σ u - s') (v - σ u), lt_min (by linarith) (by linarith), ς, rfl, k3.mono' ?_ ?_⟩
  · linarith [min_le_left (σ u - s') (v - σ u)]
  · linarith [min_le_right (σ u - s') (v - σ u)]

end IGBlueprint.Lib.N62_6Fin
