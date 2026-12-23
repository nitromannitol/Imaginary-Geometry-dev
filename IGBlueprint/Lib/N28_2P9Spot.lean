import IGBlueprint.Lib.N28_2P9Def
import IGBlueprint.Lib.N28_2P7

/-!
# Node 28.2, piece P9: the plane picture at a first contact

`spot`: at a first contact of two paths the closed traces are, in the straightening of the first path, the real line and
the past of the second path strictly on one side of it. `ae_spot`: the same for the two lines of a gate.
`Ahead.up`: a contact with a chart ahead is in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P7

namespace IGBlueprint.Lib.N28_2P9

section One

variable {a : Passage} {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {ρ : ℝ → ℝ≥0}

theorem path_contAt (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContinuousAt a.pos s :=
  localArc_continuousAt (h.ride.localArc hs)

theorem path_closed (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s < 1) : IsClosed (a.pos '' Icc 0 s) :=
  (isCompact_Icc.image_of_continuousOn (h.ride.posCont.mono fun _ hv => ⟨hv.1, hv.2.trans_lt hs⟩)).isClosed

/-- Near an interior point the closed trace is a short arc of the path. -/
theorem near_arc (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hH : a.pos s ∈ H) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z in 𝓝 (a.pos s), z ∈ a.earlier 1 → ∃ r ∈ Ioo (s - d) (s + d), a.pos r = z := by
  obtain ⟨S, h1, h2⟩ := exists_between (lt_min hs.2 (by linarith : s < s + d))
  have h3 : a.pos s ∉ a.pos '' Icc 0 (s - d) := by
    rintro ⟨r, hr, he⟩
    have := h.ride.posInj ⟨hr.1, by linarith [hr.2, hs.2]⟩ ⟨hs.1.le, hs.2⟩ he
    linarith [hr.2]
  filter_upwards [h.near hs hH ⟨h1, h2.trans_le (min_le_left _ _)⟩ 1,
    (path_closed h (by linarith [hs.2] : s - d < 1)).isOpen_compl.mem_nhds h3] with z h4 h5 h6
  obtain ⟨r, hr, he⟩ := h4 h6
  refine ⟨r, ⟨?_, hr.2.trans (h2.trans_le (min_le_right _ _))⟩, he⟩
  by_contra! hn
  exact h5 ⟨r, ⟨hr.1.le, hn⟩, he⟩

theorem earlier_sub (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s < 1) : a.earlier s ⊆ a.pos '' Icc 0 s := by
  refine closure_minimal ?_ (path_closed h hs)
  rintro _ ⟨r, hr, rfl⟩
  have h1 := hr.1
  rw [h.ride.I] at h1
  exact ⟨r, ⟨h1.1.le, hr.2⟩, rfl⟩

/-- Near its end the past is a short arc. -/
theorem near_end (h : Path a x Γ ζ ρ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {l : ℝ} (hl : l < s) :
    ∀ᶠ z in 𝓝 (a.pos s), z ∈ a.earlier s → ∃ r ∈ Ioc l s, a.pos r = z := by
  have h3 : a.pos s ∉ a.pos '' Icc 0 l := by
    rintro ⟨r, hr, he⟩
    have := h.ride.posInj ⟨hr.1, by linarith [hr.2, hs.2]⟩ ⟨hs.1.le, hs.2⟩ he
    linarith [hr.2]
  filter_upwards [(path_closed h (hl.trans hs.2)).isOpen_compl.mem_nhds h3] with z h5 h6
  obtain ⟨r, hr, he⟩ := earlier_sub h hs.2 h6
  refine ⟨r, ⟨?_, hr.2⟩, he⟩
  by_contra! hn
  exact h5 ⟨r, ⟨hr.1, hn⟩, he⟩

end One

variable {a b : Passage} {x y : ℝ} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {ρ ρ' : ℝ → ℝ≥0}

/-- **The plane picture at a first contact.** -/
theorem spot (ha : Path a x Γ ζ ρ) (hb : Path b y Δ ξ ρ') {e : Side} {t τ : ℝ} (hC : Contact a b e t τ) :
    ∃ F σ, Spot (a.earlier 1 ∪ b.earlier τ) b.pos a.pos τ t F σ := by
  obtain ⟨f, hf, hfs⟩ := hC.side
  obtain ⟨S, hS, hnew⟩ := hC.new
  have hla := ha.ride.localArc hC.ht
  have hst := arrive_strict hla (path_contAt hb hC.hτ) hC.ht.1 hC.hτ.1 hS.1 hC.meet hnew hf hfs
  have hsg : -e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
  have haH : a.pos t ∈ H := by rw [hC.meet]; exact hC.up
  obtain ⟨d, hd, hS'⟩ := straight_of hf hla
  obtain ⟨-, hstr, hcd, -, -⟩ := hS' d hd le_rfl
  -- the first path near a point of the straight arc
  have hA : ∀ r ∈ Ico t (min S (t + d)), ∀ᶠ z in 𝓝 (a.pos r), a.pos r ∈ H → z ∈ a.earlier 1 → (f.F z).im = 0 := by
    intro r hr
    by_cases hrH : a.pos r ∈ H
    · have h1 : r < t + d := hr.2.trans_le (min_le_right _ _)
      have h2 : r < 1 := (hr.2.trans_le (min_le_left _ _)).trans hS.2
      filter_upwards [near_arc ha ⟨hC.ht.1.trans_le hr.1, h2⟩ hrH (lt_min hd (sub_pos.2 h1))] with z hz _ hzm
      obtain ⟨r', hr', rfl⟩ := hz hzm
      refine hstr.real r' ⟨?_, ?_⟩
      · linarith [hr'.1, min_le_left d (t + d - r), hr.1]
      · linarith [hr'.2, min_le_right d (t + d - r)]
    · exact Eventually.of_forall fun z h => absurd h hrH
  have hmin : t < min S (t + d) := lt_min hS.1 (by linarith)
  have hac := path_contAt ha hC.ht
  refine ⟨f.F, -e.sign, hsg, ?_, ?_, ?_, hst, ?_, ?_⟩
  · rw [← hC.meet]; exact hf.2.1
  · rw [← hC.meet]
    have hd2 : 0 < min d (min t (1 - t)) / 2 := by
      have := hC.ht.1; have := hC.ht.2
      have : 0 < min d (min t (1 - t)) := lt_min hd (lt_min hC.ht.1 (by linarith))
      linarith
    obtain ⟨-, h1, h2, -, -⟩ := hS' _ hd2 (by linarith [min_le_left d (min t (1 - t))])
    filter_upwards [h1.on_arc h2] with z hz h0
    obtain ⟨r, hr, rfl⟩ := hz h0
    have h3 := (min_le_right d (min t (1 - t))).trans (min_le_left _ _)
    have h4 := (min_le_right d (min t (1 - t))).trans (min_le_right _ _)
    have h5 : r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1, hC.ht.1], by linarith [hr.2, hC.ht.2]⟩
    exact Or.inl (ha.mem_earlier h5 h5.2.le)
  · obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hC.hτ.1).1 hst
    have h1 := hA t ⟨le_rfl, hmin⟩
    rw [hC.meet] at h1
    filter_upwards [h1, near_end hb hC.hτ hl] with z h2 h3 hz
    rcases hz with hz | hz
    · exact Or.inl (h2 hC.up hz)
    · obtain ⟨r, hr, rfl⟩ := h3 hz
      rcases eq_or_lt_of_le hr.2 with h4 | h4
      · left; rw [h4, ← hC.meet, hf.2.1]; rfl
      · exact Or.inr (hl' ⟨hr.1, h4⟩)
  · rw [← hC.meet]; exact hac.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hmin,
      (hac.eventually (N28_2FinPer.isOpen_H.mem_nhds haH)).filter_mono nhdsWithin_le_nhds] with r hr hrH
    have h1 : r < S := hr.2.trans_le (min_le_left _ _)
    have h2 : r < t + d := hr.2.trans_le (min_le_right _ _)
    refine ⟨hstr.real r ⟨by linarith [hr.1], h2.le⟩, ?_⟩
    have h3 : a.pos r ∉ b.pos '' Icc 0 τ := by
      rintro ⟨v, hv, he⟩
      rcases eq_or_lt_of_le hv.2 with h4 | h4
      · rw [h4, ← hC.meet] at he
        have := ha.ride.posInj ⟨hC.ht.1.le, hC.ht.2⟩ ⟨hC.ht.1.le.trans hr.1.le, h1.trans hS.2⟩ he
        exact hr.1.ne this
      · exact hnew v ⟨hv.1, h4⟩ r ⟨hC.ht.1.le.trans hr.1.le, h1.le⟩ he.symm
    filter_upwards [hA r ⟨hr.1.le, hr.2⟩, (path_closed hb hC.hτ.2).isOpen_compl.mem_nhds h3] with z h4 h5 hz
    rcases hz with hz | hz
    · exact h4 hrH hz
    · exact absurd (earlier_sub hb hC.hτ.2 hz) h5

/-- **The plane picture at the first contacts of a gate**, and the continuity of the second line. -/
theorem ae_spot {k : ℝ} (hk : flowing k) (α β : ℝ) (e : Side) :
    ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
      let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
      (∀ t τ : ℝ, Contact a b e t τ → ∃ F σ, Spot (a.earlier 1 ∪ b.earlier τ) b.pos a.pos τ t F σ) ∧
        ∀ τ ∈ Ioo (0 : ℝ) 1, Tendsto b.pos (𝓝[<] τ) (𝓝 (b.pos τ)) := by
  have hs : (0 : ℝ) ≠ e.sign := by cases e <;> norm_num [Side.sign]
  obtain ⟨hv, -, hfa, hfb⟩ := gateOf_valid (k := k) (α := α) (β := β) hs
  have hP := N27_4Fin.prob_steps hk hv
  obtain ⟨Γ, ζ, hΓ⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := (gateOf k 0 e.sign α β).x)
    (θ := (gateOf k 0 e.sign α β).α) (N27_4Fin.gff_law hv)
  obtain ⟨Δ, ξ, hΔ⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := (gateOf k 0 e.sign α β).y)
    (θ := (gateOf k 0 e.sign α β).β) (N27_4Fin.gff_law hv)
  filter_upwards [ae_path hk hv (N27_4Fin.ready_of_free hk.1 hv hfa) hΓ,
    ae_path hk hv (N27_4Fin.ready_of_free hk.1 hv hfb) hΔ] with h h1 h2
  obtain ⟨ρ, ha⟩ := h1
  obtain ⟨ρ', hb⟩ := h2
  exact ⟨fun t τ hC => spot ha hb hC, fun τ hτ => (path_contAt hb hτ).tendsto.mono_left nhdsWithin_le_nhds⟩

end IGBlueprint.Lib.N28_2P9
