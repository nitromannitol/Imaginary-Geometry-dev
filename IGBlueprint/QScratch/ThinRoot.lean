import IGBlueprint.Lib.N78_1Image
import IGBlueprint.Lib.N78_1Join
import IGBlueprint.Lib.N78_1Gap
import IGBlueprint.Lib.N78_1Sle
import IGBlueprint.Lib.N78_1Window
import QuantumZipper.Proofs.RS.TipB
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N37_3Given
import InteractingSLE.Spec.Restart.RetEndReal
import InteractingSLE.Foundations.SLE.All

/-! `thin_trace` of `tasks/78.1/PiecesHmean.lean` (0db8719019e9): root (w3, 23 Dec).

No one-point estimate with force points. `SLE_k` has thin traces (`sle_small`). On a time window `[q, T]`
where the driver stays `1/(m+1)` away from the force points, Girsanov with a bounded drift makes the shifted
driver a Brownian motion (`window_bm`), so the run there is a conformal image (`N78_1Join.loewner_join`) of an `SLE_k`,
and conformal images of compact pieces stay thin (`small_image`). Finitely many windows cover the times at
which the tip is near a given compact set of `H` (`N78_1Gap.gap_ne`, and the curve ends on `R` or at `∞`).

`Thin`, `nearTrace` below are word for word those of PiecesHmean. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE QuantumZipper
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint.Lib.N78_1Small

def nearTrace (K : Set ℂ) (c : Curve) (ε : ℝ) : Set ℂ :=
  {z ∈ K | ∃ y : ℂ, pt y ∈ c.trace ∧ dist z y ≤ ε}

def ThinTrace (ν : Measure Curve) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points hWin → ∀ᵐ c ∂ν, ∃ α C : ℝ, 0 < α ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)

/-- The driver stays away from the force points on `[q, T]`, before the lifetime. -/
def Window (a : Stage) (w : Word) (q T : ℝ≥0) (m : ℕ) : Prop :=
  q ≤ T ∧ (T : ℝ≥0∞) < a.life ∧
    ∀ u ∈ Icc q T, ∀ s : Side, ∀ i < (w.atSide s).length, 1 / ((m : ℝ) + 1) ≤ |a.W u - a.V s i u|

/-! ### The pieces -/

/-- The simple trace stays in `H` (`IsIntegratedSLEEvolution.ae_mem_H_of_forall_ne` without force points, or
Rohde–Schramm from Leo's library). -/
theorem sle_inside (k : ℝ) (hk : 0 < k) (hk4 : k < 4) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → sleTrace k B ω t ∈ H := by
  filter_upwards [QuantumZipper.RS.ae_sleTrace_simple_of_le_four hB hk hk4.le] with ω h t ht
  exact h.2 t (NNReal.coe_pos.2 ht)

/-- A conformal map is bi-Lipschitz near a compact set, so it keeps the area bound. -/
theorem small_image (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f H) (hi : InjOn f H) (L : Set ℂ) (hL : IsCompact L)
    (hLH : L ⊆ H) (h : ThinSet L) : ThinSet (f '' L) :=
  thinSet_image f H isOpen_H hf hi L hL hLH subset_rfl h

/-- **Girsanov with a bounded drift** (`Sec5.girsanov_cutDriftT`, drift `∑ ρ x/max (x^2) (m+1)^-2` switched on
at `q`, up to the first time after `q` that a gap goes below `1/(m+1)`, capped at `n`). -/
theorem window_bm (k : ℝ) (hk : 0 < k) (w : Word) (e : Experiment) (X : e.space → Stage)
    (hR : Runs k w e.law X) (q : ℝ≥0) (m n : ℕ) :
    ∃ Q : Measure e.space, IsProbabilityMeasure Q ∧ e.law ≪ Q ∧ ∃ β : ℝ≥0 → e.space → ℝ,
      IsBrownianReal β Q ∧ ∀ᵐ ω ∂e.law, ∀ T : ℝ≥0, T ≤ n → Window (X ω) w q T m →
        ∀ s ≤ T - q, (X ω).W (q + s) - (X ω).W q = Real.sqrt k * β s ω := by
  obtain ⟨Q, hQ, hac, β, hβ, h⟩ := Lib.N78_1Window.window_bm k hk w e X hR q m n
  exact ⟨Q, hQ, hac, β, hβ, h.mono fun ω h T hT hW => h T hT hW.1 hW.2.1 hW.2.2⟩

/-- The set of pairs (curve, point near its trace) is closed; then Fubini. -/
theorem measurable_near (K : Set ℂ) (hK : IsCompact K) (ε : ℝ) :
    Measurable fun c : Curve => volume (nearTrace K c ε) :=
  measurable_volume_near K hK ε

/-! ### Assembly -/

/-- The finite points of the path of a generated stage are on the trace up to the lifetime. -/
theorem finiteTrace_path {a : Stage} (ha : a.generated) {y : ℂ} (hy : pt y ∈ a.path.trace) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = y := by
  have hg := Lib.PathMeasurable.good_of_generated ha
  rw [Lib.PathMeasurable.path_eq_raw hg, Lib.N15_3G1Cut.trace_ofRaw] at hy
  obtain ⟨u, hu⟩ := hy
  rw [Lib.PathMeasurable.raw_apply, if_pos hg] at hu
  have hfr : ∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → a.η t = a.η a.life.toNNReal := ha.2.2.1
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · set t : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal
    have e : a.η t = y := OnePoint.coe_injective hu
    by_cases ht : (t : ℝ≥0∞) ≤ a.life
    · exact ⟨t, ht, e⟩
    · have hl : a.life ≠ ⊤ := fun h => ht (h ▸ le_top)
      exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal hl).le, (hfr t (le_of_lt (not_le.1 ht))) ▸ e⟩
  · unfold Stage.endPoint at hu
    split_ifs at hu with hl
    · exact absurd hu.symm (OnePoint.coe_ne_infty y)
    · exact ⟨a.life.toNNReal, (ENNReal.coe_toNNReal hl).le, OnePoint.coe_injective hu⟩

/-- At a finite lifetime the tip is real. -/
theorem ae_end_real (k : ℝ) (w : Word) (e : Experiment) (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).life ≠ ⊤ → ((X ω).η (X ω).life.toNNReal).im = 0 := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hae, hE.2.2.2.2] with ω hω hp hl
  exact Restart.RetEnd.integratedPathEndRealStatement _ _ _ _ _ _ _ _ _ _ _ hp hω.2.1 hl

/-- The driver starts at `0`. -/
theorem ae_W_zero (k : ℝ) (w : Word) (e : Experiment) (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, (X ω).W 0 = 0 := by
  obtain ⟨-, ⟨F, B, -, hE⟩, -⟩ := hR
  filter_upwards [hE.2.2.2.2] with ω hp using hp.1

/-- **The windows.** Almost surely, every time at which the tip is in `H` has a neighbourhood whose trace is
small. -/
theorem ae_local (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (e : Experiment)
    (X : e.space → Stage) (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → (X ω).η t ∈ H →
      ∃ U ∈ 𝓝 t, ThinSet ((X ω).η '' U) := by
  choose Q hQ hPQ β hβ hag using fun p : ℚ × ℕ × ℕ => window_bm k hk w e X hR (p.1 : ℝ).toNNReal p.2.1 p.2.2
  have hsle : ∀ᵐ ω ∂e.law, ∀ p : ℚ × ℕ × ℕ,
      IsGeneratingTrace (fun t => Real.sqrt k * β p t ω) ⊤ (fun t : ℝ≥0 => sleTrace k (β p) ω t) ∧
      (∀ t : ℝ≥0, 0 < t → sleTrace k (β p) ω t ∈ H) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ H → ThinSet (range (fun t : ℝ≥0 => sleTrace k (β p) ω t) ∩ K)) ∧
      Continuous (fun t => β p t ω) ∧ β p 0 ω = 0 := by
    refine ae_all_iff.2 fun p => (hPQ p).ae_le ?_
    have := hQ p
    filter_upwards [ae_isGeneratingTrace_sleTrace (hβ p) hk, sle_inside k hk hk4 (Q p) (β p) (hβ p),
      sle_small k hk (by linarith) (Q p) (β p) (hβ p), (hβ p).cont, (hβ p).eval_zero_ae_eq_zero]
      with ω h1 h2 h3 h4 h5 using ⟨h1.1, h2, h3, h4, h5⟩
  have hjoin := ae_all_iff.2 hag
  obtain ⟨-, -, hae⟩ := id hR
  filter_upwards [hsle, hjoin, hae, Lib.N78_1Gap.gap_ne k w e X hR, ae_W_zero k w e X hR] with ω hs hj hω hgap hW0 t htl htH
  obtain ⟨⟨hWc, hVc, -⟩, hgen⟩ := hω
  set a := X ω with ha
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hgen.1.1] at htH
    exact lt_irrefl (0 : ℝ) htH
  -- the gaps are bounded below near `t`, before the lifetime
  have hfin : Finite Side := Finite.of_injective (β := Bool) (fun s => match s with | .left => false | .right => true)
    (by intro x y; cases x <;> cases y <;> simp)
  have hnear : ∀ᶠ (u : ℝ≥0) in 𝓝 t, (u : ℝ≥0∞) < a.life ∧ ∀ p : Σ s : Side, Fin (w.atSide s).length,
      |a.W t - a.V p.1 p.2 t| / 2 < |a.W u - a.V p.1 p.2 u| := by
    refine (ENNReal.continuous_coe.tendsto t |>.eventually (gt_mem_nhds htl)).and (eventually_all.2 fun p => ?_)
    have hpos : 0 < |a.W t - a.V p.1 p.2 t| :=
      abs_pos.2 (sub_ne_zero.2 (hgap t htl htH p.1 p.2 p.2.2).symm)
    exact ((hWc.sub (hVc p.1 p.2)).abs.tendsto t).eventually (lt_mem_nhds (half_lt_self hpos))
  have hm : ∀ᶠ m : ℕ in atTop, ∀ p : Σ s : Side, Fin (w.atSide s).length,
      1 / ((m : ℝ) + 1) ≤ |a.W t - a.V p.1 p.2 t| / 2 := by
    refine eventually_all.2 fun p => ?_
    have hpos : 0 < |a.W t - a.V p.1 p.2 t| / 2 :=
      half_pos (abs_pos.2 (sub_ne_zero.2 (hgap t htl htH p.1 p.2 p.2.2).symm))
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hpos)).mono fun _ h => h.le
  obtain ⟨m, hm⟩ := hm.exists
  obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0⟩ (exists_gt t)).1 hnear
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hlt)
  have hq0 : (0 : ℝ) ≤ q := le_trans l.coe_nonneg hq1.le
  set q' : ℝ≥0 := (q : ℝ).toNNReal with hq'
  have hqc : (q' : ℝ) = q := Real.coe_toNNReal _ hq0
  have hlq : l < q' := NNReal.coe_lt_coe.1 (by rw [hqc]; exact hq1)
  have hqt : q' < t := NNReal.coe_lt_coe.1 (by rw [hqc]; exact hq2)
  obtain ⟨T, htT, hTu⟩ := exists_between htu
  obtain ⟨n, hn⟩ := exists_nat_ge T
  have hwin : Window a w q' T m := by
    refine ⟨(hqt.trans htT).le, (hsub ⟨hlt.trans htT, hTu⟩).1, fun x hx s i hi => ?_⟩
    have h := hsub ⟨hlq.trans_le hx.1, hx.2.trans_lt hTu⟩
    exact (hm ⟨s, ⟨i, hi⟩⟩).trans (h.2 ⟨s, ⟨i, hi⟩⟩).le
  obtain ⟨hη, hin, hsm, hβc, hβ0⟩ := hs (q, m, n)
  obtain ⟨f, hf, hfi, hfη⟩ := Lib.N78_1Join.loewner_join a hgen hWc hW0 q' T hwin.1 hwin.2.1
    (fun s => Real.sqrt k * β (q, m, n) s ω) (continuous_const.mul hβc) (by simp [hβ0])
    (hj (q, m, n) T hn hwin) _ hη hin
  -- a compact window of times around `t`, after `q`
  obtain ⟨b, hqb, hbt⟩ := exists_between hqt
  obtain ⟨c, htc, hcT⟩ := exists_between htT
  refine ⟨Icc b c, Icc_mem_nhds hbt htc, ?_⟩
  set γ : ℝ≥0 → ℂ := fun s => sleTrace k (β (q, m, n)) ω s with hγ
  set L : Set ℂ := γ '' Icc (b - q') (c - q') with hL
  have hγc : Continuous γ := by
    have h := hη.2.1
    rwa [show {x : ℝ≥0 | (x : ℝ≥0∞) ≤ ⊤} = univ from eq_univ_of_forall fun x => show (x : ℝ≥0∞) ≤ ⊤ from le_top, continuousOn_univ] at h
  have hLc : IsCompact L := isCompact_Icc.image hγc
  have hLH : L ⊆ H := by
    rintro _ ⟨s, hs', rfl⟩
    exact hin s ((tsub_pos_of_lt hqb).trans_le hs'.1)
  have hLs : ThinSet L := small_mono (show L ⊆ range γ ∩ L from fun z hz =>
    ⟨by obtain ⟨s, -, rfl⟩ := hz; exact mem_range_self s, hz⟩) (hsm L hLc hLH)
  refine small_mono ?_ (small_image f hf hfi L hLc hLH hLs)
  rintro _ ⟨x, hx, rfl⟩
  have hqx : q' < x := hqb.trans_le hx.1
  have e1 : a.η x = f (γ (x - q')) := by
    have h := hfη (x - q') (tsub_pos_of_lt hqx) (tsub_le_tsub_right (hx.2.trans hcT.le) _)
    rwa [add_tsub_cancel_of_le hqx.le] at h
  rw [e1]
  exact mem_image_of_mem f (mem_image_of_mem γ ⟨tsub_le_tsub_right hx.1 _, tsub_le_tsub_right hx.2 _⟩)

/-- Almost surely the whole curve is thin on a given compact set of `H`. -/
theorem ae_small_path (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (e : Experiment)
    (X : e.space → Stage) (hR : Runs k w e.law X) (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ H) :
    ∀ᵐ ω ∂e.law, ThinSet (pt ⁻¹' (X ω).path.trace ∩ K) := by
  obtain ⟨-, -, hae⟩ := id hR
  filter_upwards [hae, ae_local k hk hk4 w hw e X hR, ae_end_real k w e X hR] with ω hω hloc hend
  set a := X ω
  have hgen := hω.2
  have hη : Continuous a.η := Lib.N4_3Start.eta_continuous hgen
  set Z : Set ℝ≥0 := {t | (t : ℝ≥0∞) ≤ a.life ∧ a.η t ∈ K} with hZ
  have hZcl : IsClosed Z :=
    (isClosed_le ENNReal.continuous_coe continuous_const).inter (hK.isClosed.preimage hη)
  have hZc : IsCompact Z := by
    by_cases hl : a.life = ⊤
    · have hinf : Tendsto (pt ∘ a.η) atTop (𝓝 pole) := hgen.2.2.2 hl
      have hev : ∀ᶠ t in atTop, a.η t ∉ K := by
        have : (pt '' K)ᶜ ∈ 𝓝 (pole : Sph) :=
          (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
            (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz)
        exact (hinf.eventually this).mono fun t ht h => ht (mem_image_of_mem _ h)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      exact (isCompact_Icc (a := 0) (b := N)).of_isClosed_subset hZcl
        fun t ht => ⟨zero_le, le_of_lt (lt_of_not_ge fun h => hN t h ht.2)⟩
    · refine (isCompact_Icc (a := 0) (b := a.life.toNNReal)).of_isClosed_subset hZcl fun t ht => ⟨zero_le, ?_⟩
      exact ENNReal.le_toNNReal_of_coe_le ht.1 hl
  have hZs : ThinSet (a.η '' Z) := by
    refine hZc.induction_on (p := fun s => ThinSet (a.η '' s)) (by rw [image_empty]; exact small_empty)
      (fun s t hst h => small_mono (image_mono hst) h)
      (fun s t hs ht => by rw [image_union]; exact small_union hs ht) fun t ht => ?_
    have htl : (t : ℝ≥0∞) < a.life := by
      refine lt_of_le_of_ne ht.1 fun h => ?_
      have h0 := hend (h ▸ ENNReal.coe_ne_top)
      rw [← h, ENNReal.toNNReal_coe] at h0
      exact (ne_of_gt (hKH ht.2 : 0 < (a.η t).im)) h0
    obtain ⟨U, hU, hUs⟩ := hloc t htl (hKH ht.2)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUs⟩
  refine small_mono ?_ hZs
  rintro y ⟨hy, hyK⟩
  obtain ⟨t, htl, rfl⟩ := finiteTrace_path hgen hy
  exact mem_image_of_mem _ ⟨htl, hyK⟩

/-- The property of `ThinTrace` is measurable in the curve: the area grows with `ε`. -/
theorem measurableSet_thin (K : Set ℂ) (hK : IsCompact K) :
    MeasurableSet {c : Curve | ∃ α C : ℝ, 0 < α ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)} := by
  have hmono : ∀ c, Monotone fun ε => volume (nearTrace K c ε) := fun c a b h =>
    measure_mono fun z ⟨hz, y, hy, hd⟩ => ⟨hz, y, hy, hd.trans h⟩
  simp only [fun c => exists_bound_iff _ (hmono c), setOf_exists, setOf_forall]
  exact .iUnion fun _ => .iUnion fun _ => .iInter fun _ => measurableSet_le (measurable_near K hK _) measurable_const

/-- **`thin_trace`**, in the words of PiecesHmean. -/
theorem thin_trace (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (w : Word) (hw : w.ordered) (hr : w.ready) :
    ThinTrace ((paired k w).map Prod.fst) := by
  intro K hK hKH
  rw [Lib.N4_5ZT.paired_fst hk hw]
  obtain ⟨e, X, hR, hl⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (Lib.StageLaw.exists_isStageLaw hk hw)
  have hH : K ⊆ H := hKH
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_H hH
  have hae : ∀ᵐ ω ∂e.law, ThinSet (pt ⁻¹' (X ω).path.trace ∩ cthickening δ K) :=
    ae_small_path k hk hk4 w hw e X hR _ hK.cthickening hsub
  have hp : AEMeasurable Stage.path (stageLaw k w) := Lib.PathMeasurable.aemeasurable_path hk hw
  have hX : AEMeasurable X e.law := hR.1.aemeasurable
  have hmap : e.law.map X = stageLaw k w := hl.2
  rw [← hmap] at hp
  unfold chordal
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hp hX]
  refine (ae_map_iff (hp.comp_aemeasurable hX) (measurableSet_thin K hK)).2 (hae.mono fun ω h => ?_)
  refine bound_of_small hK h _ (fun ε z hz => hz.1) δ hδ fun ε _ hεδ => ?_
  rintro z ⟨hz, y, hy, hd⟩
  have hyK : y ∈ cthickening δ K :=
    mem_cthickening_of_dist_le y z δ K hz (by rw [dist_comm]; exact hd.trans hεδ)
  exact mem_cthickening_of_dist_le z y ε _ ⟨hy, hyK⟩ hd

end IGBlueprint.E3

#print axioms IGBlueprint.E3.thin_trace
