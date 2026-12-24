import IGBlueprint.Lib.N72_8FinRidKee

/-!
# Node 72.8, `RideStep`: the rides of a walk

`Run.rides_go`: the walk rides on a strand near each time after which it goes on along the strand. `Run.rides_in`: inside a stage. `Run.rides_end`: **at a stop over the
half-plane**: the next stage with a length has the rest of the strand. `Run.rides_all`: all times over the half-plane after the first turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid later)
open IGBlueprint.Lib.N72_6Fin (stg at_unique)
open IGBlueprint.Lib.N72_8Fin.Goi (Rides)
open QuantumZipper (Hbar)

variable {k θ : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C : Set Sample} {R : Curve} {n n₀ N m : ℕ} {T T' : ℝ} {i : BoundaryTurn}

namespace Run

variable (W : Run k C b u h R n₀ N θ)
include W

/-- **The walk rides on a strand** near a time after which it goes on along the strand. -/
theorem rides_go (hi : u[(stg k b u h n).index]? = some i) (hr : (stg k b u h n).state.runs k i.θ) {S : ℝ≥0∞}
    (G : Go R T T' (stg k b u h n).state.chart ((stg k b u h n).state.strand k i.θ) S) {s₀ : ℝ≥0} (h0 : 0 < s₀)
    (hl : (s₀ : ℝ≥0∞) < ((stg k b u h n).state.strand k i.θ).life) (hs : (s₀ : ℝ≥0∞) ≤ S) (hH : ((stg k b u h n).state.strand k i.θ).η s₀ ∈ H) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (h1 : R.run t₀ = (stg k b u h n).state.chart (pt (((stg k b u h n).state.strand k i.θ).η s₀)))
    (hgo : ∀ᶠ s : ℝ≥0 in 𝓝 0, ∃ t ∈ Icc (0 : ℝ) 1, R.run t = (stg k b u h n).state.chart (pt (((stg k b u h n).state.strand k i.θ).η (s₀ + s)))) :
    Rides C k i.θ h R t₀ := by
  have hD := W.sam n i hi hr
  have hreg := hD.base.reg
  set c := stg k b u h n with hc
  set X := c.state.strand k i.θ with hX
  obtain ⟨f, β, V⟩ := N72_6Fin.views W.path n
  have hf : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ X.life → pt (f (X.η s)) = c.state.chart (pt (X.η s)) := fun s hs => V.eq _ (hreg.gen.2.1 s hs)
  obtain ⟨κ, -, κm, -, κr⟩ := G.clk s₀ hs
  have hTI : Icc T T' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc G.zero_le G.le_one
  have m0 : (s₀ : ℝ) ∈ Icc (0 : ℝ) s₀ := ⟨s₀.coe_nonneg, le_rfl⟩
  have hκ : κ s₀ = t₀ := W.simple (hTI (κr _ m0).1) (Ioo_subset_Icc_self ht) (by rw [(κr _ m0).2, h1, Real.toNNReal_coe])
  have hle : ∀ s ∈ Icc (0 : ℝ) s₀, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun s hs' =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs'.2)).trans hl.le
  refine rides_near hD V.plate (by rw [V.fld]) W.simple h0 hl hH ht (h1.trans (hf s₀ hl.le).symm) ?_ ?_
  · have e1 : Tendsto (fun s : ℝ => (s - s₀).toNNReal) (𝓝 (s₀ : ℝ)) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => (s - s₀).toNNReal) (s₀ : ℝ) := (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).continuousAt
      simpa [ContinuousAt] using this
    have e2 : ∀ᶠ s : ℝ in 𝓝 (s₀ : ℝ), ENNReal.ofReal s < X.life :=
      (ENNReal.continuous_ofReal.tendsto (s₀ : ℝ)).eventually (Iio_mem_nhds (by rw [ENNReal.ofReal_coe_nnreal]; exact hl))
    filter_upwards [e1.eventually hgo, e2, lt_mem_nhds (NNReal.coe_pos.2 h0)] with s h2 h3 h4
    rcases le_total s s₀ with h5 | h5
    · obtain ⟨h6, h7⟩ := κr s ⟨h4.le, h5⟩
      exact ⟨κ s, hTI h6, h7.trans (hf _ (hle s ⟨h4.le, h5⟩)).symm⟩
    · obtain ⟨t, h6, h7⟩ := h2
      have e3 : s₀ + (s - s₀).toNNReal = s.toNNReal := NNReal.eq (by
        rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 h5), Real.coe_toNNReal _ h4.le]; ring)
      rw [e3] at h7
      exact ⟨t, h6, h7.trans (hf _ h3.le).symm⟩
  · refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.2 h0)] with s hs'
    have h2 : s ∈ Icc (0 : ℝ) s₀ := ⟨hs'.1.le, hs'.2.le⟩
    exact ⟨κ s, ⟨(hTI (κr s h2).1).1, hκ ▸ (κm h2 m0 hs'.2).le⟩, (κr s h2).2.trans (hf _ (hle s h2)).symm⟩

variable (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i) (hr : (stg k b u h n).state.runs k i.θ)
  (hT : T ∈ Ico 0 T') (hp : (stg k b u h n).state.past = R.part 0 T)
  (G : Go R T T' (stg k b u h n).state.chart ((stg k b u h n).state.strand k i.θ) (ftime (stg k b u h n) k i))
include hi hr hT hp G

/-- **Inside a stage.** -/
theorem rides_in {v : ℝ} (hv : v ∈ Ioo T T') (hH : R.run v ∈ half) : Rides C k i.θ h R v := by
  have hreg := (W.sam n i hi hr).base.reg
  have hgeo := ((W.path.st n).live hr.1).1.geo
  change N42_1Fin.Geo (stg k b u h n).state.chart (stg k b u h n).state.past at hgeo
  rw [hp] at hgeo
  obtain ⟨s, hs0, hsS, e⟩ := G.hit v hv
  have hsl := hsS.trans_le G.life
  obtain ⟨s₁, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsS
  obtain ⟨κ, -, -, -, κr⟩ := G.clk s₁ h2.le
  refine W.rides_go hi hr G hs0 hsl hsS.le (G.up W.simple hreg hgeo ⟨hv.1, hv.2.le⟩ hs0 hsl.le e hH) ⟨hT.1.trans_lt hv.1, hv.2.trans_le G.le_one⟩ e ?_
  have h3 : 0 < s₁ - s := tsub_pos_of_lt (ENNReal.coe_lt_coe.1 h1)
  filter_upwards [Iio_mem_nhds h3] with s' hs'
  have h4 : s + s' ≤ s₁ := (add_comm s s').trans_le (lt_tsub_iff_right.1 hs').le
  obtain ⟨h5, h6⟩ := κr ((s + s' : ℝ≥0) : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 h4⟩
  exact ⟨_, Icc_subset_Icc G.zero_le G.le_one h5, by rw [h6, Real.toNNReal_coe]⟩

include hd in
/-- **At a stop over the half-plane** the next stage with a length has the rest of the strand. -/
theorem rides_end (hn : n₀ ≤ n) (hp' : (stg k b u h (n + 1)).state.past = R.part 0 T') (h1 : T' < 1) (hH : R.run T' ∈ half) : Rides C k i.θ h R T' := by
  have hD := W.sam n i hi hr
  have hreg := hD.base.reg
  have hgood := W.path.launch n i hi hr
  have hθ := W.ang n i hn hd hi
  subst hθ
  have hgeo := ((W.path.st n).live hr.1).1.geo
  change N42_1Fin.Geo (stg k b u h n).state.chart (stg k b u h n).state.past at hgeo
  have hgeo' := hgeo
  rw [hp] at hgeo'
  have hT0 : 0 < T' := hT.1.trans_lt hT.2
  -- the time of the stop
  have hS : ftime (stg k b u h n) k i ≠ ⊤ := fun e => by
    rw [G.top e, hgeo.inf] at hH
    exact N59_1Fin.half_ne hH rfl
  obtain ⟨s₀, hs⟩ : ∃ s₀ : ℝ≥0, (s₀ : ℝ≥0∞) = ftime (stg k b u h n) k i := ⟨_, ENNReal.coe_toNNReal hS⟩
  have e := G.last s₀ hs.symm
  have hl' : (s₀ : ℝ≥0∞) ≤ ((stg k b u h n).state.strand k i.θ).life := hs ▸ G.life
  have h0 : 0 < s₀ := by
    refine pos_iff_ne_zero.2 fun h2 => ?_
    rw [h2, hreg.gen.1.1, ← G.start] at e
    exact hT.2.ne' (W.simple ⟨hT0.le, h1.le⟩ ⟨hT.1, hT.2.le.trans h1.le⟩ e)
  have hη := G.up W.simple hreg hgeo' ⟨hT.2, le_rfl⟩ h0 hl' e hH
  have hl : (s₀ : ℝ≥0∞) < ((stg k b u h n).state.strand k i.θ).life := by
    refine lt_of_le_of_ne hl' fun h2 => ?_
    obtain ⟨σ, x, -, h3⟩ := N47_2Fin.Pie.tip_real hgood hr.2.1 h2.symm
    have h4 : 0 < (((stg k b u h n).state.strand k i.θ).η s₀).im := hη
    rw [h3, Complex.ofReal_im] at h4
    exact lt_irrefl _ h4
  have htest : i.test (stg k b u h n).log ((stg k b u h n).state.strand k i.θ) = s₀ := by
    rcases min_choice (i.test (stg k b u h n).log ((stg k b u h n).state.strand k i.θ)) ((stg k b u h n).state.strand k i.θ).life with h2 | h2
    · exact h2.symm.trans hs.symm
    · exact absurd (hs.trans h2) hl.ne
  obtain ⟨hR, hC⟩ := hD.test i (List.mem_of_getElem? hi) s₀ htest h0 hl
  have K := keep_stop W.path hd hi hr hs.symm h0 hη
  -- the next stage with a length
  obtain ⟨m, j, hm, K', q1, q2, q3, q4, q5⟩ := W.keep_next (hn.trans (Nat.le_succ n)) K ⟨hT0.le, h1.le⟩ h1 hp'
  have hr' : (stg k b u h m).state.runs k j.θ := by rw [q4]; exact K'.runs
  obtain ⟨T₃, hT₃, q6⟩ := W.all (m + 1)
  obtain ⟨T₂, -, -, G₂⟩ := stage_go W.hk W.path W.simple q2 q3 hr' hT₃.1 hT₃.2 q6 q5
  have hD' := (W.sam m j q3 hr').base
  obtain ⟨s₁, p1, p2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 q5
  obtain ⟨κ, -, -, -, κr⟩ := G₂.clk s₁ p2.le
  have hself := hD'.self
  rw [(congrArg (fun x => shift (stg k b u h m).state.h (x * chi k)) q4).trans K'.fld] at hself
  have hroot : openingWord (((stg k b u h n).state.strand k i.θ).reword ((stg k b u h n).state.turn k i.θ) s₀) = openingWord ((stg k b u h m).state.turn k j.θ) := by
    rw [q4, K'.turn, opening_turn]; exact K'.root.symm
  have hrest := rest_go W.rig hreg hR hC hD'.reg hD'.life hself hroot (ENNReal.coe_pos.1 p1)
  refine W.rides_go hi hr G h0 hl hs.le hη ⟨hT0, h1⟩ e ?_
  filter_upwards [hrest] with s ⟨s', h2, h3⟩
  obtain ⟨h5, h6⟩ := κr s' ⟨s'.coe_nonneg, NNReal.coe_le_coe.2 h2⟩
  refine ⟨_, Icc_subset_Icc G₂.zero_le G₂.le_one h5, h6.trans ?_⟩
  have h7 : (s' : ℝ≥0∞) ≤ ((stg k b u h m).state.strand k j.θ).life := (ENNReal.coe_le_coe.2 h2).trans (p2.le.trans G₂.life)
  rw [Real.toNNReal_coe, K'.chart (N6_1.pt_mem_closure_half' (hD'.reg.gen.2.1 s' h7)), ← h3]
  exact congrArg (stg k b u h n).state.chart (N4_6PathTip.tip_eq_all hR.ga hR.gb hR.Wa hR.Wb hR.a0 hR.b0 hR.pos hR.lt hR.life hR.shift s)

omit hi hr hT hp G in
/-- **All times over the half-plane** after the first turns. -/
theorem rides_all {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (h0 : (stg k b u h n₀).state.past = R.part 0 c) (m : ℕ) (hm : n₀ ≤ m) : ∀ T' ∈ Icc (0 : ℝ) 1,
    (stg k b u h m).state.past = R.part 0 T' → ∀ v ∈ Ioc c T', v < 1 → R.run v ∈ half → Rides C k θ h R v := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro T' hT' hp v hv
    rw [at_unique W.simple hT' hc (hp.symm.trans h0)] at hv
    exact absurd (hv.1.trans_le hv.2) (lt_irrefl _)
  | succ m hm ih =>
    intro T' hT' hp' v hv hv1 hH
    by_cases hd : (stg k b u h m).ended u
    · exact ih T' hT' (by rw [← next_ended hd]; exact hp') v hv hv1 hH
    obtain ⟨-, i, -, hi⟩ := exists_turn hd
    have hθ := W.ang m i hm hd hi
    by_cases hr : (stg k b u h m).state.runs k i.θ
    · rcases (bot_le : (0 : ℝ≥0∞) ≤ ftime (stg k b u h m) k i).eq_or_lt with e | e
      · exact ih T' hT' (by rw [← past_zero W.path hd hi hr e.symm]; exact hp') v hv hv1 hH
      obtain ⟨T, hT, hp, G⟩ := stage_go W.hk W.path W.simple hd hi hr hT'.1 hT'.2 hp' e
      rcases le_or_gt v T with h1 | h1
      · exact ih T ⟨hT.1, hT.2.le.trans hT'.2⟩ hp v ⟨hv.1, h1⟩ hv1 hH
      rw [← hθ]
      rcases hv.2.lt_or_eq with h2 | rfl
      · exact W.rides_in hi hr hT hp G ⟨h1, h2⟩ hH
      · exact W.rides_end hd hi hr hT hp G hm hp' hv1 hH
    · rcases N72_6Fin.line_of W.hk W.path W.simple hd hi hr hT'.1 hT'.2 hp' with h1 | ⟨T, hT, hp, L⟩
      · exact ih T' hT' h1 v hv hv1 hH
      rcases le_or_gt v T with h1 | h1
      · exact ih T ⟨hT.1, hT.2.le.trans hT'.2⟩ hp v ⟨hv.1, h1⟩ hv1 hH
      -- a line stage is on the real line
      exfalso
      have h2 : ∀ᶠ t in 𝓝[<] v, R.run t ∈ half := nhdsWithin_le_nhds ((N17_2Window.continuous_run R).continuousAt.preimage_mem_nhds (N17_2Far.isOpen_half.mem_nhds hH))
      obtain ⟨t, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT h1)).exists
      obtain ⟨y, hy⟩ := L t ⟨h4.1, h4.2.trans_le hv.2⟩
      rw [← hy] at h3
      exact N7_3Fin.realPt_not_half y h3

end Run

end IGBlueprint.Lib.N72_8Fin.Rid
