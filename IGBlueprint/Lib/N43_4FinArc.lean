import IGBlueprint.Lib.N43_4FinRay
import IGBlueprint.Lib.N43_4FinHlp
import IGBlueprint.Lib.N43_3FinRstDefs

/-!
# Node 43.4: the first arc is followed by the rays

`on_ray`: each position of a ray is on its curve. `first_near`: just after each time a ray of a dense list, from a seed near by, meets the
first arc. `first_pieces`: so the compact pieces of the first arc are pieces of these rays. No open input is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (Clk whl whl_mid ray_inj ae_level_simple)

local notation "𝕀" => unitInterval

variable {k θ : ℝ} {b : Steps} {z : ℂ} {d : ℕ → ℂ}

/-- Each position of a ray is on its curve. -/
theorem on_ray (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ t ∈ Lv k θ b z h, ∃ p ∈ 𝕀, (halfPath k θ b z h).run p = pt (Xr k θ b z h t) := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hz, landStep N31_2Fin.n31_2 k θ b z hk hb hz] with h hf ⟨q, hq, hl⟩ t ht
  have hP := path_of_fine hf
  have hw := hf.walks
  have hd : ∀ t ∈ Lv k θ b z h, ∀ s ≤ t, s ∈ Lv k θ b z h := fun t ⟨n, hn⟩ s hs => ⟨n, hs.trans hn⟩
  obtain ⟨φ, E, hc⟩ := N43_3Fin.exists_clk hP.ne hP.op hd
  have hcont := N43_3Fin.whl_cont hP (trk_fine hf 0).choose.bot (lands_iff.1 hl) hd hc
  have hlim := N43_3Fin.limit_whole hc hd hcont (T := Ray.endTime (around hWin z) (halfRay k θ b z h)) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z (halfRay k θ b z h)) (trk_fine hf)
  have h2 := Classical.epsilon_spec (p := fun c : Curve => directedLimit atTop (Ray.geometry hWin z (halfRay k θ b z h)) c)
    ⟨_, hlim⟩
  have h3 : halfPath k θ b z h = Curve.ofRaw (N43_3Fin.whole z (Xr k θ b z h) q φ hcont) := N43_3Fin.limit_unique h2 hlim
  have hE := hc.back t ht
  have h4 : pt (Xr k θ b z h t) ∈ (halfPath k θ b z h).trace := by
    rw [h3, N19_2.trace_ofRaw]
    refine ⟨⟨E t, hE.1.1.le, hE.1.2.le⟩, ?_⟩
    show whl z (Xr k θ b z h) q φ (E t) = _
    rw [whl_mid hE.1, hE.2]
  exact h4

/-- **A ray of the list meets the first arc soon.** -/
theorem first_near (hk : flowing k) (hk2 : k ≤ 2) (hb : b.valid) (hz : z ∈ H) (hd : denseList hWin d) :
    ∀ᵐ h ∂b.law, ∀ p u : ℝ, 0 < p → p < u → u < 1 → ∀ O ∈ 𝓝 ((halfPath k θ b z h).run p),
      ∃ i, pt (d i) ∈ O ∧ ∃ t ∈ Ioo p u, ∃ q ∈ 𝕀, (halfPath k θ b z h).run t = (halfPath k θ b (d i) h).run q := by
  have hk83 : k ≤ 8 / 3 := by linarith
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  filter_upwards [ae_short_half (θ := θ) hk hb hz hd, ae_fine_half (θ := θ) hk hb hz,
    ae_all_iff.2 fun i => ae_fine_half (θ := θ) hk hb (hdH i), ae_level_simple (θ := θ) hk hk83 hb hz,
    ae_rep (θ := θ) hk hk83 hb hz, ae_all_iff.2 fun i => on_ray (θ := θ) hk hb (hdH i)] with h h1 h2 h3 h4 ⟨⟨g, q, hW, hr⟩, _⟩ h6
  intro p u hp hpu hu O hO
  set c := halfPath k θ b z h
  have hinj := (ray_inj h2 h4).1
  have hin : ∀ x ∈ Ioo (0 : ℝ) 1, c.run x ∈ half := fun x hx => hW.open_sub ⟨x, hx, rfl⟩
  have hstart : c.run 0 = pt z := by
    show c.start = _
    rw [hW.eq, N4_3Rep.start_ofRaw, hW.zero]
  have hnz : ∀ x ∈ Ioo (0 : ℝ) 1, c.run x ≠ pt z := fun x hx e =>
    hx.1.ne (hW.simple ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ (hstart.trans e.symm))
  -- a short time after `p` within `O`
  obtain ⟨p', hp', hO'⟩ : ∃ p' ∈ Ioo p u, ∀ x ∈ Icc p p', c.run x ∈ interior O := by
    have h7 : ∀ᶠ x in 𝓝 p, c.run x ∈ interior O := (cont c).continuousAt.eventually (interior_mem_nhds.2 hO)
    obtain ⟨ε, hε, h8⟩ := Metric.eventually_nhds_iff.1 h7
    refine ⟨min ((p + u) / 2) (p + ε / 2), ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩, fun x hx => h8 ?_⟩
    have := hx.2.trans (min_le_right _ _)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1]
  have hpI : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, hpu.trans hu⟩
  have hpI' : p' ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans hp'.1, hp'.2.trans hu⟩
  obtain ⟨t₁, ht₁, e1, e2⟩ := (hr.tail p ⟨hpI.1.le, hpI.2.le⟩ (hin p hpI)).resolve_left (hnz p hpI)
  obtain ⟨t₂, ht₂, e3, e4⟩ := (hr.tail p' ⟨hpI'.1.le, hpI'.2.le⟩ (hin p' hpI')).resolve_left (hnz p' hpI')
  have hq : ∀ x ∈ Ioo (0 : ℝ) 1, c.run x ≠ q := fun x hx e => frontier_not hr.end_mem (e ▸ hin x hx)
  have h12 : t₁ < t₂ := by
    have h7 : c.run p' ∈ c.run '' Icc p 1 := ⟨p', ⟨hp'.1.le, hpI'.2.le⟩, rfl⟩
    rw [e2] at h7
    rcases h7 with h7 | ⟨t, ht, h7⟩
    · exact absurd h7 (hq p' hpI')
    · have h8 : t = t₂ := hinj ht.1 ht₂ (OnePoint.coe_injective (h7.trans e3))
      refine (h8 ▸ ht.2 : t₁ ≤ t₂).lt_of_ne fun e => ?_
      exact hp'.1.ne (hW.simple ⟨hpI.1.le, hpI.2.le⟩ ⟨hpI'.1.le, hpI'.2.le⟩ (e1.trans (e ▸ e3.symm)))
  -- positions between the two times
  have hmid : ∀ s ∈ Ioo t₁ t₂, ∃ x ∈ Ioo p p', c.run x = pt (Xr k θ b z h s) := fun s hs => by
    have hsL : s ∈ Lv k θ b z h := N28_2Fin.low_alive ht₂ hs.2.le
    have h7 : pt (Xr k θ b z h s) ∈ c.run '' Icc p 1 := by rw [e2]; exact Or.inr ⟨s, ⟨hsL, hs.1.le⟩, rfl⟩
    obtain ⟨x, hx, e5⟩ := h7
    refine ⟨x, ⟨hx.1.lt_of_ne fun e => ?_, not_le.1 fun e => ?_⟩, e5⟩
    · rw [← e, e1] at e5
      exact hs.1.ne (hinj ht₁ hsL (OnePoint.coe_injective e5))
    · have h8 : c.run x ∈ c.run '' Icc p' 1 := ⟨x, ⟨e, hx.2⟩, rfl⟩
      rw [e4, e5] at h8
      rcases h8 with h8 | ⟨t, ht, h8⟩
      · exact frontier_not hr.end_mem (h8 ▸ ⟨_, hr.path.maps hsL, rfl⟩)
      · exact hs.2.not_ge ((hinj ht.1 hsL (OnePoint.coe_injective h8)) ▸ ht.2)
  obtain ⟨r, v, h8, h9, h10, hfr⟩ := h2.exists_fresh (p := .flow k 0 0) (θ := θ) (j := 0) ht₂ h12
  have hvI : v ∈ Lv k θ b z h := N28_2Fin.low_alive ht₂ h10.le
  have hrI : r ∈ Lv k θ b z h := N28_2Fin.low_alive hvI h9.le
  have g1 : ∀ t ∈ Lv k θ b z h, (Passage.ray hWin z (halfRay k θ b z h) k θ).pos t = Xr k θ b z h t := fun t ht => h2.pos_eq ht
  have hOo : IsOpen (pt ⁻¹' interior O) := isOpen_interior.preimage OnePoint.continuous_coe
  obtain ⟨O₂, hO₂, hO₂c, hO₂s⟩ : ∃ O₂ ∈ 𝓝 (Xr k θ b z h r), IsClosed O₂ ∧ O₂ ⊆ pt ⁻¹' interior O := by
    obtain ⟨x, hx, e5⟩ := hmid r ⟨h8, h9.trans h10⟩
    have h11 : pt (Xr k θ b z h r) ∈ interior O := by rw [← e5]; exact hO' x ⟨hx.1.le, hx.2.le⟩
    obtain ⟨O₂, h12, h13, h14⟩ := exists_mem_nhds_isClosed_subset (hOo.mem_nhds h11)
    exact ⟨O₂, h12, h13, h14⟩
  obtain ⟨i, s, hs, t, ht, w, hw, htw, hOt, hag, -, -⟩ := h1 r ((r + v) / 2) v (by linarith) (by linarith) hfr O₂ (by rw [g1 r hrI]; exact hO₂)
  have hsv : s < v := by linarith [hs.2]
  have hsI : s ∈ Lv k θ b z h := N28_2Fin.low_alive hvI hsv.le
  have g2 : ∀ t ∈ Lv k θ b (d i) h, (Passage.ray hWin (d i) (halfRay k θ b (d i) h) k θ).pos t = Xr k θ b (d i) h t :=
    fun t ht => (h3 i).pos_eq ht
  change t ∈ Lv k θ b (d i) h at ht
  change w ∈ Lv k θ b (d i) h at hw
  have hst : Xr k θ b z h s = Xr k θ b (d i) h t := by
    have hp := hag.1
    rw [N28_2Fin.piece_arc, N28_2Fin.piece_arc] at hp
    obtain ⟨ς, e3, e5, e4⟩ := N28_4Fin.fol_of_piece hsv htw
      (fun p hp => N28_2Fin.locArc_of ((h2.isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc p (N28_2Fin.low_alive hvI hp.2)))
      (fun p hp => N28_2Fin.locArc_of (((h3 i).isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc p (N28_2Fin.low_alive hw hp.2))) hp
    have h11 := e4.pos s ⟨le_rfl, hsv.le⟩
    rw [e3] at h11
    exact (g1 s hsI).symm.trans (h11.symm.trans (g2 t ht))
  refine ⟨i, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := id ht
    obtain ⟨h11, -⟩ := trk_fine (h3 i) n
    refine interior_subset (hO₂s (hO₂c.mem_of_tendsto h11.bot ?_))
    filter_upwards [Iic_mem_atBot t] with t' h12
    have h13 : t' ∈ Lv k θ b (d i) h := ⟨n, le_trans h12 hn⟩
    exact hOt (subset_closure ⟨t', ⟨h13, h12⟩, g2 t' h13⟩)
  · obtain ⟨x, hx, e5⟩ := hmid s ⟨h8.trans hs.1, hsv.trans h10⟩
    obtain ⟨y, hy, e6⟩ := h6 i t ht
    exact ⟨x, ⟨hx.1, hx.2.trans hp'.2⟩, y, hy, by rw [e5, hst]; exact e6.symm⟩

/-- **The pieces of the first arc.** -/
theorem first_pieces (hk : flowing k) (hk2 : k ≤ 2) (hb : b.valid) (hz : z ∈ H) (hd : denseList hWin d) :
    ∀ᵐ h ∂b.law, Pieces (halfPath k θ b z h) d fun i => halfPath k θ b (d i) h := by
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have hS : ∀ i, ∀ᵐ h ∂b.law, z ≠ d i → ∀ p ∈ 𝕀, ∀ q ∈ 𝕀, (halfPath k θ b z h).run p = (halfPath k θ b (d i) h).run q →
      (halfPath k θ b z h).run p ∈ half → Joins (halfPath k θ b z h) p (halfPath k θ b (d i) h) q := fun i => by
    by_cases h1 : z = d i
    · exact ae_of_all _ fun _ h2 => absurd h1 h2
    · filter_upwards [sameStep k θ b z (d i) hk.1 hk2 hb hz (hdH i) h1] with h h2 _ using h2
  filter_upwards [first_near (θ := θ) hk hk2 hb hz hd, ae_all_iff.2 hS, rayStep k θ b z hk.1 hk2 hb hz,
    ae_all_iff.2 fun i => rayStep k θ b (d i) hk.1 hk2 hb (hdH i)] with h h1 h2 h3 h4
  intro r u v hr hru huv hv hin O hO
  obtain ⟨i, hi, t, ht, q, hq, e⟩ := h1 r u hr hru (huv.trans hv) O hO
  have htI : t ∈ 𝕀 := ⟨(hr.trans ht.1).le, ((ht.2.trans huv).trans hv).le⟩
  have hJ : Joins (halfPath k θ b z h) t (halfPath k θ b (d i) h) q := by
    by_cases h5 : z = d i
    · rw [← h5] at e ⊢
      have : t = q := h3.1 htI hq e
      rw [this]; exact ⟨rfl, rfl⟩
    · exact h2 i h5 t htI q hq e (hin ⟨t, ⟨ht.1.le, (ht.2.trans huv).le⟩, rfl⟩)
  obtain ⟨m, hm, h6, -⟩ := Same.init hJ h3.1 (h4 i).1 htI.1 htI.2 le_rfl hq.1 hq.2 le_rfl (t := v) ⟨(ht.2.trans huv).le, hv.le⟩
  exact ⟨i, t, ht, q, m, hq.1, hm.1, hm.2, hi, h6⟩

end IGBlueprint.Lib.N43_4Fin
