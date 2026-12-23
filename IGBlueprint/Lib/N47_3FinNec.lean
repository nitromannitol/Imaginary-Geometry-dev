import IGBlueprint.Lib.N47_3FinNer
import IGBlueprint.Lib.N47_3FinThr
import IGBlueprint.Lib.N36_2FinReaHlf
import IGBlueprint.Lib.N61_4FinGrm
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 47.3, `JoinStep`: common points of the codes of near rays

`codeO` is the curve of the ray from a seed up to its exit from a window. `near_plane`: the codes in one window from the seeds close to `x` meet the
code from `x`. `fork_plane`: close to each time, the code from `y` meets a code which starts close to its place at this time. `near_half`,
`fork_half`: the same for the field of the half-plane, for every angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N32_1Fin (rays World)
open IGBlueprint.Lib.N36_2Fin (stp exit_trk ae_codeO to_half codeO_congr)
open IGBlueprint.Lib.N31_7Fin (Fork Sim)
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam continuousOn_prefixParam)

local notation "𝕀" => unitInterval

section Plane

variable {k : ℝ} {e₁ e₂ : PlaneRay} {x y : ℂ} {W : Window}

/-- Two rays which are joined in `W` have a common point before they leave `W`. -/
theorem common_stp (h1 : Nice e₁) (h2 : Nice e₂) (hx : x ∈ points W) (hy : y ∈ points W) (hW : IsCompact (closure (points W)))
    (hj : Joined (pos e₁ x) (pos e₂ y) (points W)) : ¬ Disjoint (stp e₁ W x).trace (stp e₂ W y).trace := by
  obtain ⟨T₁, -, a2, K₁, a3⟩ := exit_trk h1 hx hW
  obtain ⟨T₂, -, b2, K₂, b3⟩ := exit_trk h2 hy hW
  obtain ⟨s, t, hm, c1, c2⟩ := hj
  have hs : s ≤ T₁ := (not_le.1 fun h => a2 (c1 T₁ h)).le
  have ht : t ≤ T₂ := (not_le.1 fun h => b2 (c2 T₂ h)).le
  refine not_disjoint_iff.2 ⟨pt (pos e₁ x s), ?_, ?_⟩
  · rw [a3, Trk.trace_crv]; exact ⟨_, Or.inr ⟨s, hs, rfl⟩, rfl⟩
  · rw [b3, Trk.trace_crv, hm.pos]; exact ⟨_, Or.inr ⟨t, ht, rfl⟩, rfl⟩

/-- The clock of the code of a path. -/
theorem trk_clk {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (hβ : Trk β z T) : ∃ χ, Clock hβ.crv (fun x => pt (prefixParam β z T x)) χ := by
  have h1 : hβ.crv = Curve.ofFun (fun x => pt (prefixParam β z T x)) := by
    rw [N1_2.ofFun_eq_ofRaw (q := hβ.raw) fun _ => rfl]; rfl
  rw [h1]
  exact N61_4Fin.clock_all (OnePoint.continuous_coe.comp_continuousOn (continuousOn_prefixParam hβ.cont hβ.bot))

/-- A ray has simple points in every interval of time. -/
theorem time_sim {e e' : ℂ → PlaneRay} {S : Set ℂ} {a : ℂ} (hW : World k e e' S) (ha : a ∈ S) {p₀ q₀ : ℝ} (hpq : p₀ < q₀) :
    ∃ t ∈ Ioo p₀ q₀, Sim (N32_1Fin.pth e a) t := by
  have Ha := hW.hub ha
  let N : ℤ → Set ℝ := fun m => if m = 0 then ∅ else N29_11Fin.line (e a) 0 ⁻¹' range (N29_11Fin.line (e a) m)
  obtain ⟨t, ht, htN⟩ := N31_7Fin.exists_off (N := N) (fun m => by
    simp only [N]
    split_ifs
    · exact isClosed_empty
    · exact (N32_1Fin.closed_line Ha.nice _).preimage (N29_11Fin.properLine Ha.nice 0).cont) hpq (fun m p q hp hpq hq hsub => by
    simp only [N] at hsub
    split_ifs at hsub with h2
    · exact hsub ⟨le_rfl, hpq.le⟩
    · exact N31_6Fin.no_run Ha (Ne.symm h2) hpq (image_subset_iff.2 hsub))
  refine ⟨t, ht, N31_7Fin.sim_of_once (hW.ridge ha) (N32_2Fin.pth_ne hW ha t) fun q hq he => ?_⟩
  have h1 : Complex.exp (N29_11Fin.line (e a) 0 q) = Complex.exp (N29_11Fin.line (e a) 0 t) :=
    add_right_cancel (b := a) ((congrFun (N29_11Fin.prj_line Ha.nice 0 a) q).trans (he.trans (congrFun (N29_11Fin.prj_line Ha.nice 0 a) t).symm))
  obtain ⟨n, hn⟩ := N31_6Fin.exists_turn h1.symm
  have h2 : N29_11Fin.line (e a) 0 t = N29_11Fin.line (e a) n q := by rw [hn, ← N31_6Fin.line_turn, zero_add]
  by_cases h0 : n = 0
  · rw [h0] at h2; exact hq ((N29_11Fin.properLine Ha.nice 0).inj h2.symm)
  · refine htN n ?_
    simp only [N, h0, ite_false]
    exact ⟨q, h2.symm⟩

/-- **The codes from the seeds close to `x` meet the code from `x`.** -/
theorem near_plane (hk : flowing k) {q : ℕ → ℂ} {w : Window × Window} (p1 : Pair univ w) (hx : x ∈ points w.1) : ∀ᵐ g ∂plaw (sd k),
    ∃ m : ℕ, ∀ n, q n ∈ points w.1 → dist (q n) x < 1 / ((m : ℝ) + 1) →
      ¬ Disjoint (codeO (sd k) x (π / 2 * (sd k).σ) w.1 w.2 (restrictField w.2 g)).trace
        (codeO (sd k) (q n) (π / 2 * (sd k).σ) w.1 w.2 (restrictField w.2 g)).trace := by
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  set S : Set ℂ := insert x (range q) ∪ dyadicSeeds ⊤ with hS
  have hSc : S.Countable := ((countable_range q).insert x).union N31_2Fin.dy_countable
  have hxS : x ∈ S := Or.inl (mem_insert _ _)
  have hqS : ∀ n, q n ∈ S := fun n => Or.inl (mem_insert_of_mem _ (mem_range_self n))
  have cpt : IsCompact (closure (points w.1)) := p1.ins.1
  have hA : ∀ n, ∀ᵐ g ∂plaw (sd k), q n ∈ points w.1 →
      codeO (sd k) (q n) (π / 2 * (sd k).σ) w.1 w.2 (restrictField w.2 g) = stp (ray F (π / 2) (q n) g) w.1 (q n) := fun n => by
    by_cases hn : q n ∈ points w.1
    · exact (ae_codeO hk hF p1 hn).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hn
  filter_upwards [N32_2Fin.good_ae N32_2Fin.gapStep N32_2Fin.lineStep N32_2Fin.fillStep N32_2Fin.clockStep N32_2Fin.nullStep
      N32_2Fin.areaStep hk hF (S := S) subset_union_right hSc,
    (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (π / 2) u, (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (-π / 2) u,
    ae_codeO (θ := π / 2) hk hF p1 hx, ae_all_iff.2 hA] with g ⟨W, c, T, Fu⟩ f1 f2 c1 c2
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (N36_2Fin.near_pair W Fu subset_union_right f1 f2 hxS (w.1.isOpen.mem_nhds hx))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m, fun n hn hd => ?_⟩
  rw [c1, c2 n hn]
  by_cases he : q n = x
  · rw [he]; exact not_disjoint_iff.2 ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  · exact common_stp (W.nL x hxS) (W.nL _ (hqS n)) hx hn cpt (h1 (hd.trans hm) (hqS n) he).1

/-- **Close to each time the code from `y` meets a code which starts close to its place at this time.** -/
theorem fork_plane (hk : flowing k) {w w' : Window × Window} (p1 : Pair univ w) (p2 : Pair univ w') (hy : y ∈ points w.1) {q : ℕ → ℂ}
    (hq : points w'.1 ∩ dyadicSeeds ⊤ ⊆ range q) {O : Set ℂ} (hO : IsOpen O) (hOw : O ⊆ points w'.1) {τ τ' : ℝ} (h0 : 0 < τ) (h01 : τ < τ') (h1 : τ' < 1) :
    ∀ᵐ g ∂plaw (sd k), (codeO (sd k) y (π / 2 * (sd k).σ) w.1 w.2 (restrictField w.2 g)).run τ ∈ pt '' O → ∃ n, q n ∈ points w'.1 ∧ q n ∈ O ∧
      ¬ Disjoint ((codeO (sd k) y (π / 2 * (sd k).σ) w.1 w.2 (restrictField w.2 g)).part τ τ').trace
        (codeO (sd k) (q n) (π / 2 * (sd k).σ) w'.1 w'.2 (restrictField w'.2 g)).trace := by
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  set S : Set ℂ := insert y (range q) ∪ dyadicSeeds ⊤ with hS
  have hSc : S.Countable := ((countable_range q).insert y).union N31_2Fin.dy_countable
  have hyS : y ∈ S := Or.inl (mem_insert _ _)
  have cpt : IsCompact (closure (points w.1)) := p1.ins.1
  have cpt' : IsCompact (closure (points w'.1)) := p2.ins.1
  have hA : ∀ n, ∀ᵐ g ∂plaw (sd k), q n ∈ points w'.1 →
      codeO (sd k) (q n) (π / 2 * (sd k).σ) w'.1 w'.2 (restrictField w'.2 g) = stp (ray F (π / 2) (q n) g) w'.1 (q n) := fun n => by
    by_cases hn : q n ∈ points w'.1
    · exact (ae_codeO hk hF p2 hn).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hn
  filter_upwards [N32_1Fin.worldStep hk hF S hSc, N31_7Fin.forkStep hk hF (π / 2) y, ae_codeO (θ := π / 2) hk hF p1 hy, ae_all_iff.2 hA]
    with g W f1 c1 c2
  rw [c1]
  intro hrun
  obtain ⟨T, -, -, K, a3⟩ := exit_trk (W.nL y hyS) hy cpt
  obtain ⟨χ, hχ⟩ := trk_clk K
  rw [a3] at hrun ⊢
  obtain ⟨a, ha, ea⟩ := hχ.surj (y := τ) ⟨h0.le, (h01.trans h1).le⟩
  obtain ⟨b, hb, eb⟩ := hχ.surj (y := τ') ⟨(h0.trans h01).le, h1.le⟩
  have hab : a < b := by
    by_contra hn
    have := hχ.mono (not_lt.1 hn)
    rw [ea, eb] at this; exact this.not_gt h01
  have ha0 : 0 < a := ha.1.lt_of_ne fun h => by rw [← h, hχ.zero] at ea; exact h0.ne ea
  have hP : ∀ x, 0 < x → prefixParam (pos (ray F (π / 2) y g) y) y T x = pos (ray F (π / 2) y g) y (T + Real.log x) := fun x hx => by
    simp only [prefixParam]; rw [ite_eq_right (not_le.2 hx)]
  set β := N32_1Fin.pth (rays F (π / 2) g) y with hβ
  set r := T + Real.log a with hr
  set r' := T + Real.log b with hr'
  have hrr : r < r' := by have := Real.log_lt_log ha0 hab; simp only [hr, hr']; linarith
  have hrT : r' ≤ T := by have := Real.log_nonpos hb.1 hb.2; simp only [hr']; linarith
  -- the times of the piece
  have hpc : ∀ s ∈ Icc r r', pt (β s) ∈ (K.crv.part τ τ').trace := fun s hs => by
    have h2 : Real.exp (s - T) ∈ Icc a b := by
      constructor
      · rw [← Real.exp_log ha0]; exact Real.exp_le_exp.2 (by linarith [hs.1])
      · rw [← Real.exp_log (ha0.trans hab)]; exact Real.exp_le_exp.2 (by linarith [hs.2])
    have h3 : Real.exp (s - T) ∈ 𝕀 := ⟨ha.1.trans h2.1, h2.2.trans hb.2⟩
    rw [N15_1.trace_part _ h0.le h01.le h1.le]
    refine ⟨χ (Real.exp (s - T)), ⟨ea ▸ hχ.mono h2.1, eb ▸ hχ.mono h2.2⟩, ?_⟩
    rw [hχ.run _ h3]
    show pt (prefixParam _ y T _) = _
    rw [hP _ (Real.exp_pos _), Real.log_exp, add_sub_cancel]
  have hOr : β r ∈ O := by
    obtain ⟨p, hp, h2⟩ := hrun
    rw [← ea, hχ.run a ha] at h2
    have h3 : p = prefixParam (pos (ray F (π / 2) y g) y) y T a := OnePoint.coe_injective h2
    rw [hP a ha0] at h3
    show pos (ray F (π / 2) y g) y (T + Real.log a) ∈ O
    rw [← h3]; exact hp
  have hrd := W.ridge hyS
  obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ∀ s ∈ Icc r (r + ε), β s ∈ O := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hrd.cont.continuousAt.preimage_mem_nhds (hO.mem_nhds hOr))
    exact ⟨ε / 2, by linarith, fun s hs => h (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])⟩
  set r₁ := min r' (r + ε) with hr₁
  obtain ⟨t₁, ht₁, hsim⟩ := time_sim W hyS (show r < r₁ from lt_min hrr (by linarith))
  obtain ⟨f, hfl⟩ := N28_4Fin.exists_flat (hrd.arc t₁)
  have hO' : O ∩ points w'.1 ∩ (closure (β '' (Ioo r r₁)ᶜ))ᶜ ∈ 𝓝 (β t₁) :=
    inter_mem (inter_mem (hO.mem_nhds (h2 t₁ ⟨ht₁.1.le, ht₁.2.le.trans (min_le_right _ _)⟩))
      (w'.1.isOpen.mem_nhds (hOw (h2 t₁ ⟨ht₁.1.le, ht₁.2.le.trans (min_le_right _ _)⟩))))
      (isClosed_closure.isOpen_compl.mem_nhds (hsim _ (Ioo_mem_nhds ht₁.1 ht₁.2)))
  obtain ⟨u, hu, huO, -, s', t', hm, h5⟩ := f1 t₁ hsim f hfl _ hO' .right
  have hs' : s' ∈ Ioo r r₁ := by
    by_contra hcon
    have h6 := (h5 t' le_rfl).2
    rw [← hm.pos] at h6
    exact h6 (subset_closure ⟨s', hcon, rfl⟩)
  obtain ⟨n, rfl⟩ := hq ⟨huO.1.2, hu⟩
  refine ⟨n, huO.1.2, huO.1.1, not_disjoint_iff.2 ⟨pt (β s'), hpc s' ⟨hs'.1.le, hs'.2.le.trans (min_le_left _ _)⟩, ?_⟩⟩
  have hnS : q n ∈ S := Or.inl (mem_insert_of_mem _ (mem_range_self n))
  obtain ⟨T₂, -, b2, K₂, b3⟩ := exit_trk (W.nL _ hnS) huO.1.2 cpt'
  have ht : t' ≤ T₂ := (not_le.1 fun h => b2 (h5 T₂ h).1.2).le
  rw [c2 n huO.1.2, b3, Trk.trace_crv]
  exact ⟨_, Or.inr ⟨t', ht, rfl⟩, congrArg pt hm.pos.symm⟩

end Plane

section Half

variable {k : ℝ} {x y : ℂ} {q : ℕ → ℂ} {w w' : Window × Window}

/-- The angle is a constant in the field. -/
theorem codeO_shift {p : Seed} {z : ℂ} {c d : ℝ} {W O U : Window} (hO : O ≤ U) (g : Fld U) :
    codeO p z c W O (restrictField O (shift g d)) = codeO p z (c + d) W O (restrictField O g) := by
  unfold codeO
  rw [N29_12Fin.restrict_shift hO, N29_8Prop.moveField_shift fun v hv => mem_around.1 hv]

/-- **From the plane to the half-plane**, for a set of fields on the outer window. -/
theorem to_law (hk : flowing k) {b : Steps} (hb : b.valid) (θ : ℝ) (p1 : Pair (points hWin) w) (hx : x ∈ points w.1) {Q : Set (Fld w.2)}
    (hQ : MeasurableSet Q) (hc : ∀ h h', fieldCongr (sd k).r h h' → (h ∈ Q ↔ h' ∈ Q)) (h : ∀ᵐ g ∂plaw (sd k), restrictField w.2 g ∈ Q) :
    ∀ᵐ g ∂b.law, restrictField w.2 (shift g ((θ - π / 2) * (sd k).σ)) ∈ Q := by
  obtain ⟨hHG, -, -, -⟩ := half_greenian
  have hm := (N25_6Fin.mean_spec hb).1
  have h1 := to_half hk (N25_6Fin.mean_spec (N42_4Fin.height_valid hb ((θ - π / 2) * (sd k).σ))).1 (p1.inside subset_rfl)
    ⟨x, subset_closure.trans p1.ins.2 hx⟩ hQ hc h
  have h2 : b.law.map (fun g => shift g ((θ - π / 2) * (sd k).σ)) = (b.withHeight ((θ - π / 2) * (sd k).σ)).law := N42_4Fin.law_height hb _
  have h3 : ∀ᵐ g ∂(b.withHeight ((θ - π / 2) * (sd k).σ)).law, restrictField w.2 g ∈ Q := h1
  rw [← h2] at h3
  exact ae_of_ae_map (f := fun g : HField => shift g ((θ - π / 2) * (sd k).σ)) (N7_4Fin.measurable_shift _).aemeasurable h3

theorem angle_add (θ σ : ℝ) : π / 2 * σ + (θ - π / 2) * σ = θ * σ := by ring

/-- **The codes from the seeds close to `x` meet the code from `x`**, in the half-plane. -/
theorem near_half (hk : flowing k) {b : Steps} (hb : b.valid) (θ : ℝ) (p1 : Pair (points hWin) w) (hx : x ∈ points w.1) :
    ∀ᵐ g ∂b.law, ∃ m : ℕ, ∀ n, q n ∈ points w.1 → dist (q n) x < 1 / ((m : ℝ) + 1) →
      ¬ Disjoint (codeO (sd k) x (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).trace
        (codeO (sd k) (q n) (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).trace := by
  have hF := N36_2Fin.exists_version hk
  have hO : w.2 ≤ hWin := subset_closure.trans p1.sub
  let Q : Set (Fld w.2) := {h | ∃ m : ℕ, ∀ n, q n ∈ points w.1 → dist (q n) x < 1 / ((m : ℝ) + 1) →
      ¬ Disjoint (codeO (sd k) x (π / 2 * (sd k).σ) w.1 w.2 h).trace (codeO (sd k) (q n) (π / 2 * (sd k).σ) w.1 w.2 h).trace}
  have hQ : MeasurableSet Q := by
    simp only [Q, ofPred_exists, ofPred_forall]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun hn => MeasurableSet.iInter fun _ => ?_
    exact ((measurable_codeO (N26_1Fin.flow_good k hk) hF hx p1.ins _).prodMk (measurable_codeO (N26_1Fin.flow_good k hk) hF hn p1.ins _))
      measurable_disjoint.compl
  have hc : ∀ h h' : Fld w.2, fieldCongr (sd k).r h h' → (h ∈ Q ↔ h' ∈ Q) := fun h h' H => by
    simp only [Q, mem_ofPred_eq, codeO_congr H]
  filter_upwards [to_law hk hb θ p1 hx hQ hc (near_plane hk (p1.mono (subset_univ _)) hx)] with g ⟨m, hm⟩
  refine ⟨m, fun n hn hd => ?_⟩
  have := hm n hn hd
  rwa [codeO_shift hO, codeO_shift hO, angle_add] at this

/-- **Close to each time the code from `y` meets a code which starts close to its place at this time**, in the half-plane. -/
theorem fork_half (hk : flowing k) {b : Steps} (hb : b.valid) (θ : ℝ) (p1 : Pair (points hWin) w) (p2 : Pair (points hWin) w') (hww : w'.2 ≤ w.2) (hy : y ∈ points w.1)
    (hq : points w'.1 ∩ dyadicSeeds ⊤ ⊆ range q) {O : Set ℂ} (hOo : IsOpen O) (hOw : O ⊆ points w'.1) {τ τ' : ℝ} (h0 : 0 < τ) (h01 : τ < τ') (h1 : τ' < 1) :
    ∀ᵐ g ∂b.law, (codeO (sd k) y (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).run τ ∈ pt '' O → ∃ n, q n ∈ points w'.1 ∧ q n ∈ O ∧
      ¬ Disjoint ((codeO (sd k) y (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).part τ τ').trace
        (codeO (sd k) (q n) (θ * (sd k).σ) w'.1 w'.2 (restrictField w'.2 g)).trace := by
  have hF := N36_2Fin.exists_version hk
  have hO : w.2 ≤ hWin := subset_closure.trans p1.sub
  have hO' : w'.2 ≤ hWin := subset_closure.trans p2.sub
  let Q : Set (Fld w.2) := {h | (codeO (sd k) y (π / 2 * (sd k).σ) w.1 w.2 h).run τ ∈ pt '' O → ∃ n, q n ∈ points w'.1 ∧ q n ∈ O ∧
      ¬ Disjoint ((codeO (sd k) y (π / 2 * (sd k).σ) w.1 w.2 h).part τ τ').trace (codeO (sd k) (q n) (π / 2 * (sd k).σ) w'.1 w'.2 (restrictField w'.2 h)).trace}
  have hOp : IsOpen (pt '' O) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hOo
  have hQ : MeasurableSet Q := by
    have m1 := measurable_codeO (N26_1Fin.flow_good k hk) hF hy p1.ins (π / 2 * (sd k).σ)
    have e : Q = ((fun h => (codeO (sd k) y (π / 2 * (sd k).σ) w.1 w.2 h).run τ) ⁻¹' (pt '' O))ᶜ ∪ ⋃ n, ⋃ (_ : q n ∈ points w'.1), ⋃ (_ : q n ∈ O),
        {h | ¬ Disjoint ((codeO (sd k) y (π / 2 * (sd k).σ) w.1 w.2 h).part τ τ').trace
          (codeO (sd k) (q n) (π / 2 * (sd k).σ) w'.1 w'.2 (restrictField w'.2 h)).trace} := by
      ext h
      simp only [Q, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
      tauto
    rw [e]
    refine ((meas_rt.comp (m1.prodMk measurable_const)) hOp.measurableSet).compl.union
      (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn => MeasurableSet.iUnion fun _ => ?_)
    exact ((CurveMeas.measurable_part.comp (m1.prodMk (measurable_const.prodMk measurable_const))).prodMk
      ((measurable_codeO (N26_1Fin.flow_good k hk) hF hn p2.ins _).comp (N25_2.measurable_restrictField hww))) measurable_disjoint.compl
  have hc : ∀ h h' : Fld w.2, fieldCongr (sd k).r h h' → (h ∈ Q ↔ h' ∈ Q) := fun h h' H => by
    simp only [Q, mem_ofPred_eq, codeO_congr H, codeO_congr (N29_12Fin.fc_restrict hww H)]
  have hP : ∀ᵐ g ∂plaw (sd k), restrictField w.2 g ∈ Q := by
    filter_upwards [fork_plane hk (p1.mono (subset_univ _)) (p2.mono (subset_univ _)) hy hq hOo hOw h0 h01 h1] with g hg
    simp only [Q, mem_ofPred_eq, N36_2Fin.restrict_two hww le_top]
    exact hg
  filter_upwards [to_law hk hb θ p1 hy hQ hc hP] with g hg
  have hg' := hg
  simp only [Q, mem_ofPred_eq, N36_2Fin.restrict_two hww hO, codeO_shift hO, codeO_shift hO', angle_add] at hg'
  exact hg'

end Half

end IGBlueprint.Lib.N47_3Fin
