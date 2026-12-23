import IGBlueprint.Lib.N69_1FinPae
import IGBlueprint.Lib.N65_4FinJ2
import IGBlueprint.Lib.N56_9FinAsm

/-!
# Node 69.1: the banks near the target are the walls of the plane

`near2`: a field of the half-plane near an interior point, with the start of the rays of countably many angles. `grm_of`: `Grm` from two curves in the
logarithmic plane. `bnk_ae`: near the target the two banks, the field and the path of the angle `θ` come from one plane field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd nf plaw pos Nice ray Germ)
open IGBlueprint.Lib.N36_2Fin (stp ae_codeO restrict_two codeO_congr exit_trk)
open IGBlueprint.Lib.N43_1Fin (codeO Pair ratW ratW_basis RatIx Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N29_11Fin (Stp)
open IGBlueprint.Lib.N28_2Fin (moveField_apply)
open IGBlueprint.Lib.N64_3Fin (Good)
variable {k α : ℝ} {b : Steps} {z : ℂ} {h : HField}
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N69_4Fin (Lgc Sht lgc_of low_part pre_trans zero_of)

/-- **A ray of the half-plane starts along the ray `e` of the plane.** -/
def Goes (k α : ℝ) (b : Steps) (z : ℂ) (h : HField) (e : PlaneRay) : Prop :=
  ∃ E : ℝ, ∃ x : Trk (pos e z) z E, (∀ r < E, pos e z r ∈ H) ∧ x.crv.Prefix (halfPath k α b z h)

theorem goes_of (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hG : Good k α b z h) {l : RatIx (points hWin)} (hl : z ∈ points (ratW (points hWin) l).1)
    {e : PlaneRay} (he : Nice e)
    (H1 : codeO (sd k) z (α * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 h) =
      stp e (ratW (points hWin) l).1 z) : Goes k α b z h e := by
  obtain ⟨T, hT, -, -, x, e1⟩ := hG.1.2 l hl
  have hp := (ratW_basis (points hWin)).pair l
  obtain ⟨T', b1, -, x', e2⟩ := exit_trk he hl hp.ins.1
  have H2 : x'.crv = x.crv := (e1.symm.trans (H1.trans e2)).symm
  refine ⟨T', x', fun r hr => hp.sub (subset_closure (subset_closure.trans hp.ins.2 (b1 r hr))), ?_⟩
  rw [H2]; exact N57_2Fin.crv_prefix hk hb hz hG hT x

/-- **Near an interior point.** -/
theorem near2 (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {Good' : WPField (sd k).r → Prop} (hG : ∀ᵐ x ∂wpField (sd k).r, Good' x)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) {A : Set ℝ} (hA : A.Countable) (c : ℝ) :
    ∀ᵐ h ∂b.law, ∃ x : WPField (sd k).r, Good' x ∧ (∃ V : Window, z ∈ points V ∧ V ≤ hWin ∧ Agr (sd k).r z c V h x.rep) ∧
      ∀ α ∈ A, Goes k α b z h (F (reduceField (sd k).r (shift x.rep (α * (sd k).σ + c)))) := by
  have hw := ratW_basis (points hWin)
  obtain ⟨l, l1, l2⟩ := hw.ex {z} (points hWin) isCompact_singleton isConnected_singleton hWin.isOpen (singleton_subset_iff.2 hz) subset_rfl
  have hzl : z ∈ points (ratW (points hWin) l).1 := l1 rfl
  set W := ratW (points hWin) l with hW
  have hp : Pair (points hWin) W := hw.pair l
  have hV : W.2 ≤ hWin := subset_closure.trans l2
  have hr : 0 < (sd k).r := N21_2.seed_r_pos (N28_4Fin.good hk)
  have h1 : ∀ᵐ y ∂plaw (sd k), Good' (nf (sd k).r z (-c) y) := by
    have := hG
    rw [← N28_4Fin.law_nf (N28_4Fin.good hk) z (-c)] at this
    exact ae_of_ae_map (N28_4Fin.measurable_nf _ _ _).aemeasurable this
  have h2 : ∀ᵐ y ∂plaw (sd k), ∀ α ∈ A, codeO (sd k) z (α * (sd k).σ) W.1 W.2 (restrictField W.2 y) = stp (ray F α z y) W.1 z ∧ Nice (ray F α z y) :=
    (ae_ball_iff hA).2 fun α _ => (ae_codeO hk hF (hp.mono (subset_univ _)) hzl).and (N28_4Fin.ae_ray hk hF α z)
  have h3 := N53_1Fin.to_half' hk (m := b.mean) (N25_6Fin.mean_spec hb).1 (V := W.2) (hp.inside subset_rfl) ⟨z, subset_closure.trans hp.ins.2 hzl⟩
    (Q := fun f => ∃ y : PlaneField, (Good' (nf (sd k).r z (-c) y) ∧ ∀ α ∈ A, codeO (sd k) z (α * (sd k).σ) W.1 W.2 (restrictField W.2 y) =
      stp (ray F α z y) W.1 z ∧ Nice (ray F α z y)) ∧ fieldCongr (sd k).r f (restrictField W.2 y)) (fun f f' H => ⟨fun ⟨y, h1, h2⟩ =>
        ⟨y, h1, N29_12Fin.fc_trans (N29_12Fin.fc_symm H) h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, N29_12Fin.fc_trans H h2⟩⟩) (by
      filter_upwards [h1, h2] with y a1 a2
      exact ⟨y, ⟨a1, a2⟩, 0, by simp [N25_2Pin.shift_zero]⟩)
  have h4 : ∀ᵐ h ∂b.law, ∀ α ∈ A, Good k α b z h := (ae_ball_iff hA).2 fun α _ => N64_3Fin.ae_good hk hb hz
  filter_upwards [show ∀ᵐ h ∂b.law, _ from h3, h4] with h ⟨y, ⟨a1, a2⟩, a3⟩ a4
  refine ⟨_, a1, ⟨W.2, subset_closure.trans hp.ins.2 hzl, hV, agr_of hr hV c a3⟩, fun α hα => ?_⟩
  rw [nf_shift hr, show -c + (α * (sd k).σ + c) = α * (sd k).σ by ring]
  exact goes_of hk hb hz (a4 α hα) hzl (a2 α hα).2 ((codeO_congr a3).trans (a2 α hα).1)


/-- **The banks near the target**, from the curves in the logarithmic plane. -/
theorem grm_of {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {E T : Side → ℝ} {κ : Side → ℝ → ℝ}
    (hu : u ∈ H) (hO : Z.occupiedAt u X) (S : Sht a c) (h1 : Lgc u (Z .right) a.pos (E .right) 0 (T .right) (κ .right))
    (h2 : Lgc u (Z .left) c.pos (E .left) m (T .left) (κ .left)) (b₀ : ℝ) : ∃ b T₀ T', b ≤ b₀ ∧ Grm u Z X a c m b T₀ T' κ := by
  have hd0 : ∀ z, deck 0 z = z := fun z => by simp [deck]
  have hl : ∀ s, ProperLine (sh a c m s) := fun s => by
    cases s
    · exact N29_2.properLine_deck S.lc m
    · exact S.la
  have hT0 : ∀ s, 0 < T s := fun s => by cases s; exacts [h2.T0, h1.T0]
  have hlt : ∀ s, ∀ t ∈ Ioo 0 (T s), κ s t < E s := fun s => by cases s; exacts [h2.lt, h1.lt]
  have hmo : ∀ s, StrictMonoOn (κ s) (Ioo 0 (T s)) := fun s => by cases s; exacts [h2.mono, h1.mono]
  have hsu : ∀ s, ∀ r < E s, ∃ t ∈ Ioo 0 (T s), κ s t = r := fun s => by cases s; exacts [h2.surj, h1.surj]
  have heq : ∀ s, ∀ t ∈ Ioo 0 (T s), value ((Z s).run t) ∈ H ∧ (Z s).run t = pt (value ((Z s).run t)) ∧ lg u (value ((Z s).run t)) = sh a c m s (κ s t) := fun s t ht => by
    cases s
    · exact ⟨(h2.half t ht).1, (h2.half t ht).2, h2.eq t ht⟩
    · exact ⟨(h1.half t ht).1, (h1.half t ht).2, (h1.eq t ht).trans (hd0 _)⟩
  -- the common time
  obtain ⟨T', t0, t1, t2⟩ : ∃ T', 0 < T' ∧ (∀ s, T' < T s) ∧ T' < 1 := by
    refine ⟨min (min (T .left) (T .right)) 1 / 2, by have := lt_min (lt_min (hT0 .left) (hT0 .right)) one_pos; linarith, fun s => ?_, ?_⟩
    · have := lt_min (lt_min (hT0 .left) (hT0 .right)) one_pos
      have h3 : min (min (T .left) (T .right)) 1 ≤ T s := by cases s; exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
      linarith
    · have := min_le_right (min (T .left) (T .right)) 1; linarith
  have tI : ∀ s, T' ∈ Ioo 0 (T s) := fun s => ⟨t0, t1 s⟩
  choose bs hbs using fun s => low_part (hl s) (κ s T')
  set b := min (min (min (bs .left) (bs .right)) (Real.log (ctr u).im)) b₀ with hb
  have hb1 : ∀ s, b ≤ bs s := fun s => by cases s; exacts [((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _), ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)]
  -- the early time
  have h3 : ∀ s, ∃ t ∈ Ioo 0 (T s), ∀ r ∈ Ioo 0 t, (sh a c m s (κ s r)).re < b - 1 := fun s => by
    obtain ⟨R, hR⟩ := ((hl s).lo.eventually_lt_atBot (b - 1)).exists_forall_of_atBot
    obtain ⟨t, ht, e⟩ := hsu s (min R (κ s T')) ((min_le_right _ _).trans_lt (hlt s _ (tI s)))
    refine ⟨t, ht, fun r hr => hR _ ?_⟩
    have := hmo s ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2
    exact (this.le.trans e.le).trans (min_le_left _ _)
  choose ts hts hlow using h3
  set T₀ := min (min (ts .left) (ts .right)) T' with hT₀
  have k0 : 0 < T₀ := lt_min (lt_min (hts .left).1 (hts .right).1) t0
  have k1 : ∀ s, T₀ ≤ ts s := fun s => by cases s; exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
  refine ⟨b, T₀, T', min_le_right _ _, ?_⟩
  · refine ⟨hu, hO, ⟨S.la, S.lc, S.h1, S.h2⟩, fun ζ h => om_left (h.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hu, k0, min_le_right _ _, t2, fun s t ht => ?_,
      fun s => (hmo s).mono (Ioo_subset_Ioo_right (t1 s).le), fun s t ht => hlow s t ⟨ht.1, ht.2.trans_le (k1 s)⟩, fun s x hx => ?_, fun s t ht x hx => ?_, S.fra, S.frc⟩
    · obtain ⟨g1, g2, g3⟩ := heq s t ⟨ht.1, ht.2.trans (t1 s)⟩
      obtain ⟨g4, g5⟩ := mm_lg hu g1
      rw [g3] at g4 g5
      exact ⟨g4, by rw [g5]; exact g2⟩
    · have g1 := hbs s x (hx.trans_le (hb1 s))
      obtain ⟨t, ht, e⟩ := hsu s x (g1.trans (hlt s _ (tI s)))
      exact ⟨t, ⟨ht.1, ((hmo s).lt_iff_lt ht (tI s)).1 (by rw [e]; exact g1)⟩, e⟩
    · have ht2 : t ∈ Ioo 0 (T s) := ⟨ht.1, ht.2.trans (t1 s)⟩
      obtain ⟨t', ht', e⟩ := hsu s x (hx.trans (hlt s t ht2))
      exact ⟨t', ⟨ht'.1, (((hmo s).lt_iff_lt ht' ht2).1 (by rw [e]; exact hx)).trans ht.2⟩, e⟩

theorem small_in {V : Window} {v : ℂ} (hv : v ∈ points V) : ∃ b : ℝ, ∀ ζ : ℂ, ζ.re < b → v + Complex.exp ζ ∈ points V := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 V.isOpen v hv
  refine ⟨Real.log ε, fun ζ hζ => h ?_⟩
  rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hε).1 hζ

theorem prj_eq {L : ℝ → ℂ} {e : PlaneRay} {v : ℂ} (h : ∀ r, Complex.exp (L r) = e.η r) : pos e v = fun r => v + Complex.exp (L r) :=
  funext fun r => by show e.η r + v = _; rw [h, add_comm]

/-- **The banks, the field and the path of the angle near the target.** -/
theorem bnk_ae (h66 : N56_9Fin.Used66_3) {K θ : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {Tq : Set HField}
    {Gc : HField → Curve} (hP : ∀ᵐ x ∂wpField (sd (dual K)).r, Pf K u Tq Gc θ x) :
    ∀ᵐ g ∂w.field K, ∃ (x : WPField (sd (dual K)).r) (V : Window) (n : ℤ) (b T T' : ℝ) (κ : Side → ℝ → ℝ), Pf K u Tq Gc θ x ∧
      Agr (sd (dual K)).r (ctr u) (π * chi (dual K)) V (centeredOut (dual K) g) x.rep ∧ (∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V) ∧
      Grm u (geometricBanks K w u g) (fullLift K w u g) (trn n (lo K x)) (trn n (up K x)) 0 b T T' κ ∧
      Goes (dual K) (θ - π) (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K θ x) := by
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  have hF := N40_2Rep.planeVersion_spec (N28_4Fin.good hk) hk.2
  have hA := near2 hk (N47_2Fin.outerSteps_valid K w) (ctr_mem hu) hP hF (A := {-π/2, π/2, θ - π}) (by simp) (π * chi (dual K))
  filter_upwards [N65_4Fin.out_ae w hA, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2] with g hg h1 h2
  obtain ⟨x, hx, ⟨V, v1, -, v2⟩, hr⟩ := hg
  obtain ⟨-, hX, -, -, hO⟩ := h1.1
  have hry : ∀ α β : ℝ, α + π = β → Goes (dual K) α (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (planeVersion (sd (dual K))
      (reduceField (sd (dual K)).r (shift x.rep (α * (sd (dual K)).σ + π * chi (dual K))))) →
      Goes (dual K) α (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K β x) := fun α β e h => by
    have : α * (sd (dual K)).σ + π * chi (dual K) = β * (sd (dual K)).σ := by rw [← e, add_mul]; rfl
    rwa [this] at h
  have g1 := hry (-π/2) (π/2) (by ring) (hr _ (by simp))
  have g2 := hry (π/2) (3*π/2) (by ring) (hr _ (by simp))
  have g3 := hry (θ - π) θ (by ring) (hr _ (by simp))
  set Z := geometricBanks K w u g with hZ
  have key : ∀ (s : Side) (L : ℝ → ℂ) (e : PlaneRay), ProperLine L → (∀ r, Complex.exp (L r) = e.η r) →
      Goes (dual K) s.θ (w.outerSteps K) (ctr u) (centeredOut (dual K) g) e → ∃ E₀ m T κ, Lgc u (Z s) L E₀ m T κ := fun s L e hL he hg => by
    obtain ⟨E₀, y, y1, y2⟩ := hg
    have hsub : (Z s).trace ⊆ Z.closed := fun z hz => N66_1Fin.rim_closed Z (by cases s; exacts [Or.inl hz, Or.inr hz])
    have hst := h2 s
    unfold outwardArrival Arrival.stem at hst
    simp only [add_sub_cancel_right] at hst
    have hp : (halfPath (dual K) s.θ (w.outerSteps K) (ctr u) (centeredOut (dual K) g)).Prefix ((Z s).map (coverOut u)) :=
      ⟨_, N4_1.firstTime_mem _ _, hst⟩
    have hpr := prj_eq (v := ctr u) he
    rw [hpr] at y1
    obtain ⟨y', hy'⟩ : ∃ y' : Trk (fun r => ctr u + Complex.exp (L r)) (ctr u) E₀, y'.crv = y.crv := by
      clear y2; revert y; rw [hpr]; exact fun y => ⟨y, rfl⟩
    obtain ⟨m, T, κ, h1, -⟩ := lgc_of hu (hO.1.1.1 s).1 (((hO.1.1.1 s).2.1).trans hX) (hsub.trans hO.1.2.2.1)
      ((N66_1Fin.out_cont hu).comp_continuousOn (hO.2.1.mono hsub)) y' (fun _ => rfl) hL.cont hL.inj y1 (pre_trans (hy' ▸ y2) hp)
    exact ⟨E₀, m, T, κ, h1⟩
  have t1 : Side.right.θ = -π/2 := by simp [Side.θ, Side.sign]
  have t2 : Side.left.θ = π/2 := by simp [Side.θ, Side.sign]
  obtain ⟨E₁, n, T₁, κ₁, k1⟩ := key .right _ _ hx.sht.la hx.elo (t1 ▸ g1)
  obtain ⟨E₂, m, T₂, κ₂, k2⟩ := key .left _ _ hx.sht.lc hx.eup (t2 ▸ g2)
  have j1 : Lgc u (Z .right) (trn n (lo K x)).pos E₁ 0 T₁ κ₁ := { k1 with eq := fun t ht => (k1.eq t ht).trans (dk0 _).symm }
  have j2 : Lgc u (Z .left) (trn n (up K x)).pos E₂ (m - n) T₂ κ₂ :=
    { k2 with eq := fun t ht => (k2.eq t ht).trans (by show _ = deck (m - n) (deck n _); rw [dkk, sub_add_cancel]) }
  obtain ⟨b₀, hb₀⟩ := small_in v1
  have S := hx.sht.turn n
  have hm : m - n = 0 := zero_of (E := fun s => s.select E₂ E₁) (T := fun s => s.select T₂ T₁) (κ := fun s => s.select κ₂ κ₁) hu hO hX S j1 j2
  rw [hm] at j2
  obtain ⟨b, T, T', hb, G⟩ := grm_of (E := fun s => s.select E₂ E₁) (T := fun s => s.select T₂ T₁) (κ := fun s => s.select κ₂ κ₁) hu hO S j1 j2 b₀
  exact ⟨x, V, n, b, T, T', _, hx, v2, fun ζ hζ => hb₀ ζ (hζ.trans_le hb), G, g3⟩

end IGBlueprint.Lib.N69_1Fin
