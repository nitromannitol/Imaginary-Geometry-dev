import IGBlueprint.Lib.N15_8FinInn
import IGBlueprint.Lib.N15_8FinTarget

/-!
# Node 15.8: the first line follows the path in the left pocket of the second one

`second_of`: let `E` be the path of the pocket field with the target `∞` and `v` the one with the target
`1`. If they step along each other, `E` leaves through the far side, and the first line follows `E`,
then `Second y v x` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N5_3Fin (Good)

local notation "I" => unitInterval

/-- Following up to every earlier time gives following up to the time. -/
theorem reach_gen {e d : Curve} {A B : Sph → Sph} (hA : ContinuousOn (A ∘ e.run) I)
    (hB : ContinuousOn (B ∘ d.run) I) {τ : ℝ} (hτ0 : 0 < τ) (hτI : τ ∈ I)
    (h : ∀ S ∈ Ico 0 τ, ∃ s ∈ I, B (d.run s) = A (e.run S) ∧
      ∀ u ∈ Icc 0 s, ∃ u' ∈ Icc 0 S, B (d.run u) = A (e.run u')) :
    ∃ s ∈ I, B (d.run s) = A (e.run τ) ∧
      ∀ u ∈ Ico 0 s, ∃ u' ∈ Ico 0 τ, B (d.run u) = A (e.run u') := by
  obtain ⟨S, hSmono, hSlt, hSlim⟩ := exists_seq_strictMono_tendsto' hτ0
  have hSI : ∀ n, S n ∈ Ico 0 τ := fun n => ⟨(hSlt n).1.le, (hSlt n).2⟩
  have hSI' : ∀ n, S n ∈ I := fun n => ⟨(hSI n).1, (hSI n).2.le.trans hτI.2⟩
  choose s hs hsΨ hsb using fun n => h (S n) (hSI n)
  obtain ⟨s', hs', φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq hs
  have h1 : Tendsto (fun n => B (d.run (s (φ n)))) atTop (𝓝 (B (d.run s'))) :=
    (hB s' hs').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hs _⟩)
  have h2 : Tendsto (fun n => A (e.run (S (φ n)))) atTop (𝓝 (A (e.run τ))) :=
    (hA τ hτI).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hSlim.comp hφ.tendsto_atTop, Eventually.of_forall fun n => hSI' _⟩)
  refine ⟨s', hs', tendsto_nhds_unique h1 (h2.congr fun n => (hsΨ _).symm), fun u hu => ?_⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hu.2)).exists
  obtain ⟨u', hu', hue⟩ := hsb (φ n) u ⟨hu.1, le_of_lt hn⟩
  exact ⟨u', ⟨hu'.1, lt_of_le_of_lt hu'.2 (hSI _).2⟩, hue⟩

/-- A path off the far side is covered by the images of the smaller disks. -/
theorem cover_disk {e : Curve} {σ : ℝ} (hσ : σ * σ = 1) {rad : ℕ → ℝ} (hmono : Monotone rad)
    (hrad : ∀ x < 1, ∃ m, x < rad m) {τ : ℝ} (hτI : τ ∈ I)
    (hin : ∀ t ∈ Ico 0 τ, ∃ z ∈ ball (0 : ℂ) 1, e.run t = pt (koe σ 1 z)) :
    ∀ S ∈ Ico 0 τ, ∃ m, ∀ t ∈ Icc 0 S, ∃ z ∈ ball (0 : ℂ) (rad m), e.run t = pt (koe σ 1 z) := by
  intro S hS
  set O : ℕ → Set Sph := fun m => pt '' (koe σ 1 '' (ball 0 1 ∩ ball 0 (rad m)))
  have hO : ∀ m, IsOpen (O m) := by
    intro m
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    exact SmallGammaGeodesics.CC.isOpen_image_conf (isOpen_ball.inter isOpen_ball)
      ((sym_koe hσ one_pos).diff.mono inter_subset_left) ((sym_koe hσ one_pos).inj.mono inter_subset_left)
  have hK : IsCompact (e.run '' Icc 0 S) :=
    isCompact_Icc.image_of_continuousOn ((run_cont e).mono fun t ht =>
      ⟨ht.1, ht.2.trans (hS.2.le.trans hτI.2)⟩)
  have hcov : e.run '' Icc 0 S ⊆ ⋃ m, O m := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hzt⟩ := hin t ⟨ht.1, lt_of_le_of_lt ht.2 hS.2⟩
    obtain ⟨m, hm⟩ := hrad _ (mem_ball_zero_iff.1 hz)
    exact mem_iUnion.2 ⟨m, koe σ 1 z, ⟨z, ⟨hz, mem_ball_zero_iff.2 hm⟩, rfl⟩, hzt.symm⟩
  have hdir : Directed (· ⊆ ·) O := by
    refine directed_of_isDirected_le fun i j hij => ?_
    exact image_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball (hmono hij))))
  obtain ⟨m, hm⟩ := hK.elim_directed_cover O hO hcov hdir
  refine ⟨m, fun t ht => ?_⟩
  obtain ⟨_, ⟨z, ⟨-, hz⟩, rfl⟩, h⟩ := hm (mem_image_of_mem _ ht)
  exact ⟨z, hz, h.symm⟩

/-- The coordinate change on the sphere. -/
theorem up_turn {ζ : ℂ} (h : ζ + 1 ≠ 0) : up (turn (pt ζ)) = pt (mv 1 1 ζ) := by
  show translate _ (exchange (translate _ (pt ζ))) = _
  rw [show translate ((1 : ℝ) : ℂ) (pt ζ) = pt (ζ + ((1 : ℝ) : ℂ)) from rfl,
    N6_3.exchange_pt (by rwa [Complex.ofReal_one])]
  show pt (-(ζ + ((1 : ℝ) : ℂ))⁻¹ + ((1 : ℝ) : ℂ)) = pt (((1 : ℝ) : ℂ) - (ζ + ((1 : ℝ) : ℂ))⁻¹)
  congr 1
  ring

theorem up_turn_real {t : ℝ} (ht : t ≠ -1) : up (turn (realPt t)) = realPt (1 - (t + 1)⁻¹) := by
  rw [turn_real ht, up_real]
  congr 1
  ring

theorem closure_cases {q : Sph} (h : q ∈ closure half) :
    q = pole ∨ q ∈ half ∨ ∃ t : ℝ, q = realPt t := by
  rcases N1_1.mem_cl_cases h with rfl | ⟨z, hz, rfl⟩
  · exact Or.inl rfl
  · have hz' : 0 ≤ z.im := hz
    rcases hz'.lt_or_eq with h1 | h1
    · exact Or.inr (Or.inl ⟨z, h1, rfl⟩)
    · refine Or.inr (Or.inr ⟨z.re, ?_⟩)
      show pt z = pt ((z.re : ℝ) : ℂ)
      congr 1
      exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1.symm)

theorem mem_far {q : Sph} : q ∈ flk .right 1 ↔ q = pole ∨ ∃ x : ℝ, 1 ≤ x ∧ q = realPt x := by
  show q ∈ insert pole (realPt '' {x : ℝ | (1 : ℝ) ≤ Side.right.sign * x}) ↔ _
  have e : {x : ℝ | (1 : ℝ) ≤ Side.right.sign * x} = {x | 1 ≤ x} := by
    ext x
    show (1 : ℝ) ≤ 1 * x ↔ 1 ≤ x
    rw [one_mul]
  rw [e]
  constructor
  · rintro (h | ⟨x, hx, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, h.symm⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, h.symm⟩

/-- **The path with the target `1` leaves together with the path with the target `∞`.** -/
theorem cut_of {E v : Curve} (hEc : E.trace ⊆ closure half) {τ₀ X : ℝ} (hτ0 : 0 < τ₀)
    (hτI : τ₀ ∈ I) (hX : 1 < X) (hEX : E.run τ₀ = realPt X)
    (hoff : ∀ r ∈ Ico 0 τ₀, E.run r ∉ flk .right 1) (hv : Good v)
    (hAl : ∀ m, Along (koe (-1) 1) (koe 1 1) E v (rad (3 / 4) m)) :
    ∃ υ, Cut v υ ∧ up (turn (v.run υ)) = E.run τ₀ ∧
      ∀ u ∈ Ico 0 υ, ∃ u' ∈ Ico 0 τ₀, up (turn (v.run u)) = E.run u' := by
  have hin : ∀ t ∈ Ico 0 τ₀, ∃ z ∈ ball (0 : ℂ) 1, E.run t = pt (koe (-1) 1 z) := by
    intro t ht
    have h1 := hoff t ht
    rw [mem_far] at h1
    push Not at h1
    have key : ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ 0 < -1 * ζ.re) → E.run t = pt (ζ + 1) →
        ∃ z ∈ ball (0 : ℂ) 1, E.run t = pt (koe (-1) 1 z) := by
      intro ζ hζ he
      obtain ⟨z, hz, -, hze⟩ := koe_surj (σ := -1) (by norm_num) one_pos hζ
      refine ⟨z, hz, he.trans ?_⟩
      rw [← hze]
      congr 1
      push_cast
      ring
    rcases closure_cases (hEc ⟨t, ⟨ht.1, ht.2.le.trans hτI.2⟩, rfl⟩) with h | ⟨ζ, hζ, h⟩ | ⟨x, h⟩
    · exact absurd h h1.1
    · refine key (ζ - 1) (Or.inl ?_) ?_
      · have : 0 < ζ.im := hζ
        simpa using this
      · rw [sub_add_cancel]; exact h.symm
    · refine key ((x : ℂ) - 1) (Or.inr ⟨by simp, ?_⟩) ?_
      · have h2 : x < 1 := by
          by_contra hn
          exact h1.2 x (not_lt.1 hn) h
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
        linarith
      · rw [sub_add_cancel]; exact h
  have hcov := cover_disk (e := E) (σ := -1) (by norm_num) (rad_mono (θ := 3 / 4) (by norm_num))
    (fun x hx => by
      obtain ⟨m, hm⟩ := rad_exists hx
      exact ⟨m, hm.trans (rad_lt (by norm_num) m)⟩) hτI hin
  have hMc : Continuous (up ∘ turn) := cont_up.comp cont_turn
  have hchg : ∀ m, ∀ z ∈ N6_3Nest.cdisk (rad (3 / 4) m), up (turn (pt (koe 1 1 z))) = pt (koe (-1) 1 z) := by
    intro m z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      exact mem_ball_zero_iff.2 (hz.2.trans_lt (rad_lt_one (by norm_num) m))
    obtain ⟨h1, h2⟩ := koe_change hzb
    rw [up_turn h1, h2]
  obtain ⟨υ, hυ, h1, h2⟩ := reach_gen (e := E) (d := v) (A := id) (B := up ∘ turn)
    (run_cont E) (hMc.comp_continuousOn (run_cont v)) hτ0 hτI fun S hS => by
      obtain ⟨m, hm⟩ := hcov S hS
      obtain ⟨s, hs, ⟨z, hz, hz1, hz2⟩, h3⟩ := hAl m S ⟨hS.1, hS.2.le.trans hτI.2⟩ hm
      refine ⟨s, hs, ?_, fun u hu => ?_⟩
      · show up (turn (v.run s)) = E.run S
        rw [hz1, hz2, hchg m z hz]
      · obtain ⟨u', hu', z', hz', h4, h5⟩ := h3 u hu
        refine ⟨u', hu', ?_⟩
        show up (turn (v.run u)) = E.run u'
        rw [h4, h5, hchg m z' hz']
  have hinj : Function.Injective (up ∘ turn) := inj_up.comp inj_turn
  have h1' : up (turn (v.run υ)) = realPt X := h1.trans hEX
  have hX1 : 0 < X - 1 := by linarith
  have hvυ : v.run υ = realPt (-1 - (X - 1)⁻¹) := by
    refine hinj (h1'.trans ?_)
    show realPt X = up (turn (realPt (-1 - (X - 1)⁻¹)))
    have h5 := inv_pos.2 hX1
    rw [up_turn_real (by linarith)]
    congr 1
    rw [show -1 - (X - 1)⁻¹ + 1 = -(X - 1)⁻¹ by ring, inv_neg, inv_inv]
    ring
  have hlt : -1 - (X - 1)⁻¹ < -1 := by have := inv_pos.2 hX1; linarith
  refine ⟨υ, ⟨⟨lt_of_le_of_ne hυ.1 fun h => ?_, lt_of_le_of_ne hυ.2 fun h => ?_⟩, ⟨_, hlt, hvυ.symm⟩, ?_⟩,
    h1, h2⟩
  · rw [← h, show v.run 0 = realPt 0 from hv.2.1] at hvυ
    have := N9_8.realPt_injective hvυ
    linarith
  · rw [h, show v.run 1 = pole from hv.2.2.1] at hvυ
    exact OnePoint.coe_ne_infty _ hvυ.symm
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', h3⟩ := h2 u hu
    have h4 := hoff u' hu'
    rw [← show up (turn (v.run u)) = E.run u' from h3, mem_far] at h4
    push Not at h4
    rcases closure_cases (hv.2.2.2 ⟨u, ⟨hu.1, hu.2.le.trans hυ.2⟩, rfl⟩) with h | h | ⟨t, h⟩
    · exact absurd (by rw [h, turn_pole, up_zero]) (h4.2 1 le_rfl)
    · exact Or.inl h
    · refine Or.inr ⟨t, ?_, h.symm⟩
      by_contra hn
      rcases (not_lt.1 (show ¬ (-1 : ℝ) < t from hn)).lt_or_eq with h5 | h5
      · refine h4.2 (1 - (t + 1)⁻¹) ?_ (by rw [h, up_turn_real h5.ne])
        have := inv_lt_zero.2 (show t + 1 < 0 by linarith)
        linarith
      · exact h4.1 (by rw [h, h5, turn_mark, up_pole])

theorem noMeeting_symm {a b : Curve} (h : NoMeeting a b ∨ FirstJoin a b) :
    NoMeeting b a ∨ FirstJoin b a := by
  rcases h with h | ⟨s, t, hs, ht, h1, h2, h3⟩
  · exact Or.inl (Disjoint.symm h)
  · refine Or.inr ⟨t, s, ht, hs, ?_, h2.symm, h3.symm⟩
    have := congrArg Curve.start h3
    rw [N31_6.start_part, N31_6.start_part] at this
    exact this ▸ h1

/-- **The first line is read from the second one and the path `v` in its pocket.** -/
theorem second_of {y E v x : Curve} {p : Pocket} (h : Inn y p) (hEs : E.Simple)
    (hE0 : E.run 0 = pt 0) (hEc : E.trace ⊆ closure half) (hEsc : Esc .right 1 E) (hv : Good v)
    (hAl : ∀ m, Along (koe (-1) 1) (koe 1 1) E v (rad (3 / 4) m)) (hx : Good x)
    (hm : NoMeeting x (y.map up) ∨ FirstJoin x (y.map up))
    (hF : ∀ m, Follows p 1 (0 - 1) E x (rad 1 m)) : Second y v x := by
  obtain ⟨⟨τ₀, hτI⟩, ⟨X, hX, hEX⟩, hoff⟩ := hEsc
  have hX' : 1 < X := by
    have : (1 : ℝ) < 1 * X := hX
    linarith
  have hEX' : E.run τ₀ = realPt X := (N17_2Chart.run_coe E ⟨τ₀, hτI⟩).trans hEX
  have hoff' : ∀ r ∈ Ico 0 τ₀, E.run r ∉ flk .right 1 := by
    intro r hr
    have h1 := hoff ⟨r, hr.1, hr.2.le.trans hτI.2⟩ (show (r : ℝ) < τ₀ from hr.2)
    rwa [← N17_2Chart.run_coe E ⟨r, hr.1, hr.2.le.trans hτI.2⟩] at h1
  have hτ0 : 0 < τ₀ := by
    refine lt_of_le_of_ne hτI.1 fun h0 => ?_
    rw [← h0, hE0] at hEX'
    have := N9_8.realPt_injective (show realPt 0 = realPt X from hEX')
    linarith
  obtain ⟨υ, hc, h1, h2⟩ := cut_of hEc hτ0 hτI hX' hEX' hoff' hv hAl
  have hp := h.spec.1
  have hdn : ∀ z, translate ((p.side.sign * 1 : ℝ) : ℂ) z = down z := fun z => by
    rw [h.sign]
    show translate _ z = translate _ z
    congr 1
    push_cast
    ring
  have hdn' : ∀ z, translate ((0 - 1 : ℝ) : ℂ) z = down z := fun z => by
    show translate _ z = translate _ z
    congr 1
    push_cast
    ring
  obtain ⟨s, hs, a1, a2, a3, a4⟩ := visit h.good hp one_pos hEc hτ0 hτI
    (fun t ht => by
      rw [hdn]
      have h3 := hoff' t ht
      rw [mem_far] at h3
      push Not at h3
      rcases closure_cases (hEc ⟨t, ⟨ht.1, ht.2.le.trans hτI.2⟩, rfl⟩) with h4 | h4 | ⟨z, h4⟩
      · exact absurd h4 h3.1
      · exact Or.inl (N5_2L.translate_half (by simp) h4)
      · refine Or.inr ⟨z - 1, ?_, by rw [h4, down_real]⟩
        have h5 : z < 1 := by
          by_contra hn
          exact h3.2 z (not_lt.1 hn) h4
        show 0 < p.side.sign * (z - 1)
        rw [h.sign]
        linarith)
    (by
      refine ⟨X - 1, ?_, by rw [hdn, hEX', down_real]⟩
      show 0 < p.side.opp.sign * (X - 1)
      rw [h.side]
      show 0 < (1 : ℝ) * (X - 1)
      linarith) hF
  rw [hdn'] at a1 a2 a3
  have hC : ∀ z, p.chart (turn z) = inn y z := fun z => by rw [h.eq]; rfl
  have hYs := simple_up h.good.1 h.good.2.2.2
  have hYt : (y.map up).trace = up '' y.trace := N6_3Fin.map_trace_of cont_up _
  have hmem : ∀ q, q ∈ (y.map up).trace ↔ down q ∈ y.trace := by
    intro q
    rw [hYt]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rwa [down_up]
    · exact fun hq => ⟨down q, hq, up_down q⟩
  obtain ⟨τ, hJ⟩ := joined_of_first hx.1 (noMeeting_symm hm) hs ((hmem _).2 a2)
    (fun h3 => a3 (by rw [h3]; rfl)) fun u hu h3 => (a4 u hu).1 (by
      rw [hdn']; exact (hmem _).1 h3)
  have hes := part_sub hv.2.2.2 le_rfl hc.mem.1.le hc.mem.2.le
  have hvs : (v.part 0 υ).Simple := N4_5B.simple_part hv.1 le_rfl hc.mem.1 hc.mem.2.le
  have hvt : (v.part 0 υ).trace = v.run '' Icc 0 υ :=
    N15_1.trace_part v le_rfl hc.mem.1.le hc.mem.2.le
  refine ⟨υ, s, τ, hc, hJ.symm, ?_⟩
  refine map_eq_part hvs hes h.pcont h.pinj hx.1 hJ.t.1 hJ.t.2.le ?_ ?_ ?_
  · rw [N31_6.start_part, show v.run 0 = pt 0 from hv.2.1, h.pzero]
    exact hx.2.1
  · rw [N31_6.finish_part]
    show x.run s = up (inn y (v.run υ))
    rw [← hC, ← up_down (x.run s), a1, hdn, ← h1, down_up]
  · intro u hu
    obtain ⟨-, u', hu', h3⟩ := a4 u hu
    rw [hdn', hdn] at h3
    have hK : E.run '' Icc 0 τ₀ ⊆ (up ∘ turn) '' (v.run '' Icc 0 υ) := by
      refine N6_4Fin.arc_sub hEs ((conn_part v le_rfl hc.mem.2.le).image _
        (cont_up.comp cont_turn).continuousOn) ?_ ⟨le_rfl, zero_le_one⟩ hτI ?_ ?_
      · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        rcases hr.2.lt_or_eq with h4 | h4
        · obtain ⟨r', hr', h5⟩ := h2 r ⟨hr.1, h4⟩
          exact ⟨r', ⟨hr'.1, hr'.2.le.trans hτI.2⟩, h5.symm⟩
        · exact ⟨τ₀, hτI, by rw [h4]; exact h1.symm⟩
      · refine ⟨_, ⟨0, ⟨le_rfl, hc.mem.1.le⟩, rfl⟩, ?_⟩
        show up (turn (v.run 0)) = E.run 0
        rw [show v.run 0 = pt 0 from hv.2.1, hE0, turn_zero, up_real,
          show (-1 : ℝ) + 1 = 0 by norm_num]
        rfl
      · exact ⟨_, ⟨υ, ⟨hc.mem.1.le, le_rfl⟩, rfl⟩, h1⟩
    obtain ⟨q, hq, hqe⟩ := hK ⟨u', ⟨hu'.1, hu'.2.le⟩, rfl⟩
    refine ⟨q, hvt ▸ hq, ?_⟩
    show up (inn y q) = x.run u
    rw [← hC, ← up_down (x.run u), h3, ← hqe]
    show up (p.chart (turn q)) = up (p.chart (down (up (turn q))))
    rw [down_up]

end IGBlueprint.Lib.N15_8Fin
