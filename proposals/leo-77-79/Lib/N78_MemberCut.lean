import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N78_MemberSlit
import IGBlueprint.Lib.N78_MemberTip

/-! Members of the records of block Q: one `OuterObservation` with `good` and one `AnnularCut`
with `marked` and `separated`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Function

open scoped ComplexOrder

namespace IGBlueprint.Lib.N78_Member
open IGBlueprint IGBlueprint.Lib

lemma inv_diff {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hVn : V.Nontrivial)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f V) (hi : InjOn f V) :
    IsOpen (f '' V) ∧ DifferentiableOn ℂ (invFunOn f V) (f '' V) := by
  have hder : ∀ z ∈ V, HasStrictDerivAt f (deriv f z) z ∧ deriv f z ≠ 0 := fun z hz =>
    ⟨(hd.analyticAt (hV.mem_nhds hz)).hasStrictDerivAt,
      QuantumZipper.CA.deriv_ne_zero_of_injOn hV hd hi hz⟩
  have hopen : IsOpen (f '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z, hz, rfl⟩
    rw [← (hder z hz).1.map_nhds_eq (hder z hz).2]
    exact image_mem_map (hV.mem_nhds hz)
  refine ⟨hopen, fun y hy => ?_⟩
  have hc := N27_4.continuousOn_invFunOn_of_univalent hV hVc hVn hd hi
  obtain ⟨z, hz, rfl⟩ := hy
  have hz' : invFunOn f V (f z) = z := hi.leftInvOn_invFunOn hz
  refine (HasDerivAt.of_local_left_inverse (f := f) (f' := deriv f z)
    (hc.continuousAt (hopen.mem_nhds (mem_image_of_mem _ hz))) ?_ (hder z hz).2
    ?_).differentiableAt.differentiableWithinAt
  · rw [hz']
    exact (hder z hz).1.hasDerivAt
  · filter_upwards [hopen.mem_nhds (mem_image_of_mem _ hz)] with w hw
    exact invFunOn_eq hw

lemma continuousOn_invFunOn' {f : ℂ → ℂ} {s : Set ℂ} (hs : IsCompact s) (hc : ContinuousOn f s)
    (hi : InjOn f s) : ContinuousOn (invFunOn f s) (f '' s) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (s ∩ t),
    ((hs.inter_right ht).image_of_continuousOn (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at h1
    exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, mem_image_of_mem _ hx⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], mem_image_of_mem _ hx⟩

lemma nontrivial_of_open {V : Set ℂ} (hV : IsOpen V) (hn : V.Nonempty) : V.Nontrivial := by
  obtain ⟨z, hz⟩ := hn
  exact (infinite_of_mem_nhds z (hV.mem_nhds hz)).nontrivial

/-! ## The outer observation -/

def S0 : Slit := slit

def H : ℂ → ℂ := Classical.choose S0.exists_H

lemma H_spec : ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
    DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧ 0 < deriv H 0 ∧ H '' ball 0 1 = S0.U ∧
    H '' sphere 0 1 = S0.γ '' sphere 0 1 := Classical.choose_spec S0.exists_H

def G : ℂ → ℂ := invFunOn H (closedBall 0 1)

lemma G_H {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : G (H z) = z :=
  H_spec.2.1.leftInvOn_invFunOn hz

lemma H_G {p : ℂ} (hp : p ∈ S0.U) : G p ∈ ball (0:ℂ) 1 ∧ H (G p) = p := by
  rw [← H_spec.2.2.2.2.2.1] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  rw [G_H (ball_subset_closedBall hz)]
  exact ⟨hz, rfl⟩

/-- The two halves of the circle of radius one half, each followed by a radius to 0. -/
def loop1 (t : ℝ) : ℂ :=
  if t ≤ 1/2 then ((1/2 : ℝ) : ℂ) * cis (Real.pi - 2*Real.pi*t) else ((1 - t : ℝ) : ℂ)

def loop2 (t : ℝ) : ℂ :=
  if t ≤ 1/2 then ((1/2 : ℝ) : ℂ) * cis (-(2*Real.pi*t)) else ((t - 1 : ℝ) : ℂ)

lemma norm_cis' (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma continuous_cis : Continuous cis :=
  (Complex.continuous_ofReal.mul continuous_const).cexp

lemma continuous_loop1 : Continuous loop1 := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ fun t ht => ?_
  · exact (continuous_const.mul (continuous_cis.comp
      (continuous_const.sub (continuous_const.mul continuous_id)))).continuousOn
  · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
  · rw [show t = 1/2 from ht,
      show Real.pi - 2*Real.pi*(1/2) = 0 by ring, show (1:ℝ) - 1/2 = 1/2 by norm_num]
    simp [cis]

lemma continuous_loop2 : Continuous loop2 := by
  refine continuous_if_le continuous_id continuous_const ?_ ?_ fun t ht => ?_
  · exact (continuous_const.mul (continuous_cis.comp
      (continuous_const.mul continuous_id).neg)).continuousOn
  · exact (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
  · rw [show t = 1/2 from ht,
      show -(2*Real.pi*(1/2)) = -Real.pi by ring, show (1/2:ℝ) - 1 = -(1/2) by norm_num]
    have : cis (-Real.pi) = -1 := by
      unfold cis
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [this]
    push_cast; ring

lemma loop1_mem {t : ℝ} (ht : t ∈ unitInterval) : loop1 t ∈ closedBall (0:ℂ) (1/2) := by
  rw [mem_closedBall_zero_iff]
  unfold loop1
  split_ifs with h
  · rw [norm_mul, norm_cis', Complex.norm_real]; norm_num
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [not_le.1 h]

lemma loop2_mem {t : ℝ} (ht : t ∈ unitInterval) : loop2 t ∈ closedBall (0:ℂ) (1/2) := by
  rw [mem_closedBall_zero_iff]
  unfold loop2
  split_ifs with h
  · rw [norm_mul, norm_cis', Complex.norm_real]; norm_num
  · rw [Complex.norm_real, Real.norm_of_nonpos (by linarith [ht.2])]
    linarith [not_le.1 h]

/-- A radius one half arc of angle at most `π`, then a segment of smaller radius. -/
lemma inj_loop_aux {f g : ℝ → ℂ} {a : ℝ → ℝ} (hf : ∀ t, f t = ((1/2 : ℝ) : ℂ) * cis (a t))
    (ha : InjOn a unitInterval) (hc : ∀ t ∈ unitInterval, t ≤ 1/2 → ∀ u ∈ unitInterval,
      u ≤ 1/2 → cis (a t) = cis (a u) → a t = a u)
    (hg : ∀ t ∈ unitInterval, ¬ t ≤ 1/2 → ‖g t‖ = 1 - t) (hgi : InjOn g unitInterval) :
    InjOn (fun t => if t ≤ 1/2 then f t else g t) unitInterval := by
  have hfn : ∀ t, ‖f t‖ = 1/2 := fun t => by
    rw [hf, norm_mul, norm_cis', Complex.norm_real]; norm_num
  intro t ht u hu e
  simp only at e
  split_ifs at e with h1 h2 h2
  · rw [hf, hf] at e
    exact ha ht hu (hc t ht h1 u hu h2 (mul_left_cancel₀ (by norm_num) e))
  · have := congrArg (‖·‖) e
    simp only [hfn, hg u hu h2] at this
    exact absurd (not_le.1 h2) (by linarith)
  · have := congrArg (‖·‖) e
    simp only [hfn, hg t ht h1] at this
    exact absurd (not_le.1 h1) (by linarith)
  · exact hgi ht hu e

lemma cis_inj {x y : ℝ} (h : |x - y| < 2*Real.pi) (e : cis x = cis y) : x = y := by
  unfold cis at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have h1 : x = y + n * (2*Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 : x - y = n * (2*Real.pi) := by linarith
  rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)] at h
  have h3 : |(n:ℝ)| < 1 := (mul_lt_iff_lt_one_left (by positivity)).1 h
  have h4 : |n| < 1 := by exact_mod_cast h3
  have h5 : n = 0 := Int.abs_lt_one_iff.1 h4
  rw [h5] at h2
  simp at h2
  linarith

lemma injOn_loop1 : InjOn loop1 unitInterval := by
  refine inj_loop_aux (a := fun t => Real.pi - 2*Real.pi*t) (fun _ => rfl) ?_ ?_ ?_ ?_
  · intro t _ u _ e
    simp only at e
    exact mul_left_cancel₀ (by positivity : (2*Real.pi) ≠ 0) (by linarith)
  · intro t ht h1 u hu h2 e
    refine cis_inj ?_ e
    have hπ := Real.pi_pos
    rw [abs_lt]
    constructor <;> nlinarith [ht.1, hu.1]
  · intro t ht _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
  · intro t _ u _ e
    have := Complex.ofReal_injective e
    linarith

lemma injOn_loop2 : InjOn loop2 unitInterval := by
  refine inj_loop_aux (a := fun t => -(2*Real.pi*t)) (fun _ => rfl) ?_ ?_ ?_ ?_
  · intro t _ u _ e
    simp only at e
    exact mul_left_cancel₀ (by positivity : (2*Real.pi) ≠ 0) (by linarith)
  · intro t ht h1 u hu h2 e
    refine cis_inj ?_ e
    have hπ := Real.pi_pos
    rw [abs_lt]
    constructor <;> nlinarith [ht.1, hu.1]
  · intro t ht _
    rw [Complex.norm_real, Real.norm_of_nonpos (by linarith [ht.2])]
    ring
  · intro t _ u _ e
    have := Complex.ofReal_injective e
    linarith

lemma continuousOn_loop1 : ContinuousOn (fun t => S0.h (loop1 t)) unitInterval :=
  (S0.continuousOn_h.mono (Slit.half_sub.trans ball_subset_closedBall)).comp
    continuous_loop1.continuousOn fun _ ht => loop1_mem ht

lemma continuousOn_loop2 : ContinuousOn (fun t => S0.h (loop2 t)) unitInterval :=
  (S0.continuousOn_h.mono (Slit.half_sub.trans ball_subset_closedBall)).comp
    continuous_loop2.continuousOn fun _ ht => loop2_mem ht

lemma injOn_path1 : InjOn (fun t => S0.h (loop1 t)) unitInterval := fun _ ht _ hu e =>
  injOn_loop1 ht hu (S0.injOn_h (Slit.half_sub (loop1_mem ht)) (Slit.half_sub (loop1_mem hu)) e)

lemma injOn_path2 : InjOn (fun t => S0.h (loop2 t)) unitInterval := fun _ ht _ hu e =>
  injOn_loop2 ht hu (S0.injOn_h (Slit.half_sub (loop2_mem ht)) (Slit.half_sub (loop2_mem hu)) e)

def path1 : Curve := Curve.ofFun fun t => S0.h (loop1 t)

def path2 : Curve := Curve.ofFun fun t => S0.h (loop2 t)

lemma path1_trace : path1.trace = range fun u : unitInterval => S0.h (loop1 u) := by
  unfold path1
  rw [N1_1.ofFun_eq_rawOf continuousOn_loop1, N4_7Dim.trace_ofRaw]
  rfl

lemma path2_trace : path2.trace = range fun u : unitInterval => S0.h (loop2 u) := by
  unfold path2
  rw [N1_1.ofFun_eq_rawOf continuousOn_loop2, N4_7Dim.trace_ofRaw]
  rfl

lemma path1_finish : path1.finish = pole := by
  unfold path1
  rw [N1_1.ofFun_eq_rawOf continuousOn_loop1, N4_3Rep.finish_ofRaw]
  show S0.h (loop1 1) = pole
  have : loop1 1 = 0 := by
    unfold loop1
    rw [if_neg (by norm_num)]
    norm_num
  rw [this]
  exact S0.pole

lemma path2_finish : path2.finish = pole := by
  unfold path2
  rw [N1_1.ofFun_eq_rawOf continuousOn_loop2, N4_3Rep.finish_ofRaw]
  show S0.h (loop2 1) = pole
  have : loop2 1 = 0 := by
    unfold loop2
    rw [if_neg (by norm_num)]
    norm_num
  rw [this]
  exact S0.pole

def outer : OuterObservation where
  paths := (path1, path2)
  receiverEnds := fun j => if j then (2, 3) else (0, 1)
  jumps := []
  offsets := fun _ => 0
  seeds := fun j => (if j then -3 else 6) + Complex.I/4
  spots := fun j => (if j then -3 else 6, 1/2)

lemma outer_region : outer.region = S0.Ω := by
  have h1s : path1.trace ⊆ S0.h '' closedBall 0 (1/2) := by
    rw [path1_trace]
    rintro x ⟨u, rfl⟩
    exact mem_image_of_mem _ (loop1_mem u.2)
  have h2s : path2.trace ⊆ S0.h '' closedBall 0 (1/2) := by
    rw [path2_trace]
    rintro x ⟨u, rfl⟩
    exact mem_image_of_mem _ (loop2_mem u.2)
  have hsub : path1.trace ∪ path2.trace ⊆ S0.h '' closedBall 0 (1/2) := union_subset h1s h2s
  have hΩ : S0.Ω ⊆ (path1.trace ∪ path2.trace)ᶜ := compl_subset_compl.2 hsub
  show connectedComponentIn (path1.trace ∪ path2.trace)ᶜ (pt 0) = S0.Ω
  have h1 : S0.Ω ⊆ connectedComponentIn (path1.trace ∪ path2.trace)ᶜ (pt 0) :=
    S0.isPreconnected_Ω.subset_connectedComponentIn S0.zero_mem_Ω hΩ
  refine Subset.antisymm ?_ h1
  have hO : IsOpen (S0.h '' ball 0 (1/2)) := by
    have := S0.isClosed_compl_ball.isOpen_compl
    rwa [compl_compl] at this
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union S0.isOpen_Ω hO ?_ ?_
    ⟨pt 0, h1 S0.zero_mem_Ω, S0.zero_mem_Ω⟩
  · exact disjoint_left.2 fun x hx h => hx (image_mono ball_subset_closedBall h)
  · intro x hx
    have hxt := connectedComponentIn_subset _ _ hx
    by_cases hΩx : x ∈ S0.Ω
    · exact Or.inl hΩx
    right
    have hx2 : x ∈ S0.h '' closedBall 0 (1/2) := not_not.1 hΩx
    obtain ⟨u, hu, rfl⟩ := hx2
    refine ⟨u, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne fun e => ?_), rfl⟩
    -- the circle of radius one half lies on the two paths
    set a := Complex.arg u with ha
    have hπ := Real.pi_pos
    have ha1 := Complex.neg_pi_lt_arg u
    have ha2 := Complex.arg_le_pi u
    have hu' : ((1/2 : ℝ) : ℂ) * cis a = u := by
      rw [← e]
      exact Complex.norm_mul_exp_arg_mul_I u
    rcases le_or_gt 0 a with h | h
    · refine hxt (Or.inl ?_)
      rw [path1_trace]
      have ht : (Real.pi - a) / (2*Real.pi) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have ht0 : 0 ≤ (Real.pi - a) / (2*Real.pi) := div_nonneg (by linarith) (by positivity)
      refine ⟨⟨_, ht0, ht.trans (by norm_num)⟩, ?_⟩
      show S0.h (loop1 _) = S0.h u
      unfold loop1
      rw [if_pos ht, mul_div_cancel₀ _ (by positivity : (2*Real.pi) ≠ 0), sub_sub_cancel, hu']
    · refine hxt (Or.inr ?_)
      rw [path2_trace]
      have ht : (-a) / (2*Real.pi) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have ht0 : 0 ≤ (-a) / (2*Real.pi) := div_nonneg (by linarith) (by positivity)
      refine ⟨⟨_, ht0, ht.trans (by norm_num)⟩, ?_⟩
      show S0.h (loop2 _) = S0.h u
      unfold loop2
      rw [if_pos ht, mul_div_cancel₀ _ (by positivity : (2*Real.pi) ≠ 0), neg_neg, hu']

open Classical in
def chart0 : SphereMap := fun x => if x ∈ closure disc then pt (H (value x)) else pole

lemma chart0_pt {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : chart0 (pt z) = pt (H z) := by
  have : pt z ∈ closure disc := by
    rw [Slit.closure_disc]; exact mem_image_of_mem _ hz
  unfold chart0
  rw [if_pos this]
  rfl

lemma chart0_coord : EqOn (localCoord chart0) H (ball 0 1) := fun z hz => by
  show value (chart0 (pt z)) = H z
  rw [chart0_pt (ball_subset_closedBall hz)]
  rfl

lemma continuousOn_value_pt {s : Set ℂ} : ContinuousOn value (pt '' s) := by
  rintro x ⟨z, -, rfl⟩
  exact ((OnePoint.continuousAt_coe (f := value)).2 continuousAt_id).continuousWithinAt

lemma mapsTo_value_pt {s : Set ℂ} : MapsTo value (pt '' s) s := by
  rintro x ⟨z, hz, rfl⟩
  exact hz

lemma isRegion_pt {s : Set ℂ} (ho : IsOpen s) (hc : IsConnected s) : IsRegion (pt '' s) :=
  ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ho, hc.image _ OnePoint.continuous_coe.continuousOn⟩

lemma isRegion_disc : IsRegion disc :=
  isRegion_pt isOpen_ball ((convex_ball _ _).isConnected ⟨0, mem_ball_self one_pos⟩)

lemma isRegion_Ω : IsRegion S0.Ω :=
  ⟨S0.isOpen_Ω, ⟨pt 0, S0.zero_mem_Ω⟩, S0.isPreconnected_Ω⟩

lemma chart0_spec : chart0 (pt 0) = pt 0 ∧ Extended chart0 disc outer.region ∧
    0 < (deriv (localCoord chart0) 0).re ∧ (deriv (localCoord chart0) 0).im = 0 ∧
    ∀ z ∉ closure disc, chart0 z = pole := by
  have hH := H_spec
  have hder : deriv (localCoord chart0) 0 = deriv H 0 :=
    Filter.EventuallyEq.deriv_eq (chart0_coord.eventuallyEq_of_mem
      (ball_mem_nhds _ one_pos))
  have hpos := Complex.lt_def.1 hH.2.2.2.2.1
  refine ⟨by rw [chart0_pt (mem_closedBall_self zero_le_one), hH.2.2.2.1], ?_,
    by rw [hder]; simpa using hpos.1, by rw [hder]; simpa using hpos.2.symm,
    fun z hz => if_neg hz⟩
  have hcont : ContinuousOn chart0 (closure disc) := by
    have h1 : ContinuousOn (fun x => pt (H (value x))) (closure disc) := by
      rw [Slit.closure_disc]
      exact OnePoint.continuous_coe.comp_continuousOn
        (hH.1.comp continuousOn_value_pt mapsTo_value_pt)
    exact h1.congr fun x hx => if_pos hx
  rw [outer_region]
  refine ⟨⟨isRegion_disc, isRegion_Ω, ⟨?_, ?_, ?_⟩, hcont.mono subset_closure, ?_⟩, hcont⟩
  · rintro x ⟨z, hz, rfl⟩
    rw [chart0_pt (ball_subset_closedBall hz), ← S0.pt_U, ← hH.2.2.2.2.2.1]
    exact mem_image_of_mem _ (mem_image_of_mem _ hz)
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ e
    rw [chart0_pt (ball_subset_closedBall ha), chart0_pt (ball_subset_closedBall hb)] at e
    rw [hH.2.1 (ball_subset_closedBall ha) (ball_subset_closedBall hb)
      (OnePoint.coe_injective e)]
  · intro y hy
    rw [← S0.pt_U, ← hH.2.2.2.2.2.1] at hy
    obtain ⟨w, ⟨z, hz, rfl⟩, rfl⟩ := hy
    exact ⟨pt z, mem_image_of_mem _ hz, chart0_pt (ball_subset_closedBall hz)⟩
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    obtain rfl := OnePoint.coe_injective e
    exact (hH.2.2.1.differentiableAt (isOpen_ball.mem_nhds hw)).congr_of_eventuallyEq
      (chart0_coord.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw))

lemma diskChart_spec : outer.diskChart (pt 0) = pt 0 ∧ Extended outer.diskChart disc outer.region ∧
    0 < (deriv (localCoord outer.diskChart) 0).re ∧
    (deriv (localCoord outer.diskChart) 0).im = 0 ∧
    ∀ z ∉ closure disc, outer.diskChart z = pole :=
  Classical.epsilon_spec (p := fun f : SphereMap => f (pt 0) = pt 0 ∧ Extended f disc outer.region ∧
    0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧
    ∀ z ∉ closure disc, f z = pole) ⟨chart0, chart0_spec⟩

theorem outer_good : outer.good := by
  have h := diskChart_spec
  refine ⟨path1_finish, path2_finish, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    fun j => by cases j <;> norm_num [outer], ?_, fun j => ?_, ?_,
    by simp [outer], by simp [outer]⟩
  · rw [disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    change a ∈ Ioo (0:ℝ) 1 at ha
    change b ∈ Ioo (2:ℝ) 3 at hb
    unfold cis at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h1 : b = a + n * (2*Real.pi) := by
      have := congrArg Complex.im hn
      simpa using this
    have h3 := Real.pi_gt_three
    rcases le_or_gt n 0 with hn0 | hn0
    · have : (n:ℝ) ≤ 0 := by exact_mod_cast hn0
      nlinarith [ha.2, hb.1, Real.pi_pos]
    · have : (1:ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [ha.1, hb.2, Real.pi_pos]
  · show outer.seeds j ∈ interior (ball (outer.spots j).1 (outer.spots j).2)
    rw [isOpen_ball.interior_eq]
    show dist ((if j then -3 else 6) + Complex.I/4) (if j then (-3:ℂ) else 6) < 1/2
    rw [dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_I]
    norm_num
  · show Disjoint (interior (ball (6:ℂ) (1/2))) (interior (ball (-3:ℂ) (1/2)))
    rw [isOpen_ball.interior_eq, isOpen_ball.interior_eq]
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    norm_num

/-- Condition (1): there is an outer observation with `good`. -/
theorem exists_good : ∃ M : OuterObservation, M.good := ⟨outer, outer_good⟩

/-- Every map with the properties of `diskChart` is `H` on the closed disk. -/
lemma chart_unique {F : SphereMap} (h0 : F (pt 0) = pt 0) (hF : Extended F disc outer.region)
    (hre : 0 < (deriv (localCoord F) 0).re) (him : (deriv (localCoord F) 0).im = 0) :
    ∀ z ∈ closedBall (0:ℂ) 1, F (pt z) = pt (H z) := by
  have hH := H_spec
  rw [outer_region] at hF
  set f := localCoord F with hf
  have hpt : ∀ z ∈ ball (0:ℂ) 1, pt (f z) = F (pt z) ∧ f z ∈ S0.U := by
    intro z hz
    have h1 : F (pt z) ∈ S0.Ω := hF.1.2.2.1.mapsTo (mem_image_of_mem _ hz)
    rw [← S0.pt_U] at h1
    obtain ⟨w, hw, e⟩ := h1
    have : f z = w := by
      show value (F (pt z)) = w
      rw [← e]; rfl
    exact ⟨by rw [this, e], this ▸ hw⟩
  have hfd : DifferentiableOn ℂ f (ball 0 1) := fun z hz => by
    refine (hF.1.2.2.2.2 z (mem_image_of_mem _ hz) fun e => ?_).differentiableWithinAt
    rw [← (hpt z hz).1] at e
    exact OnePoint.coe_ne_infty _ e
  have hfi : InjOn f (ball 0 1) := fun a ha b hb e => by
    have h1 : F (pt a) = F (pt b) := by rw [← (hpt a ha).1, ← (hpt b hb).1, e]
    exact OnePoint.coe_injective
      (hF.1.2.2.1.injOn (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h1)
  have hfU : f '' ball 0 1 = S0.U := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => (hpt z hz).2) fun p hp => ?_
    have h1 : pt p ∈ S0.Ω := by rw [← S0.pt_U]; exact mem_image_of_mem _ hp
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hF.1.2.2.1.surjOn h1
    exact ⟨z, hz, OnePoint.coe_injective ((hpt z hz).1.trans e)⟩
  have hf0 : f 0 = 0 := by
    show value (F (pt 0)) = 0
    rw [h0]; rfl
  have hHi : InjOn H (ball 0 1) := hH.2.1.mono ball_subset_closedBall
  have hbn : (ball (0:ℂ) 1).Nontrivial :=
    nontrivial_of_open isOpen_ball ⟨0, mem_ball_self one_pos⟩
  have hbc : IsPreconnected (ball (0:ℂ) 1) := (convex_ball _ _).isPreconnected
  have hIH := inv_diff isOpen_ball hbc hbn hH.2.2.1 hHi
  have hIf := inv_diff isOpen_ball hbc hbn hfd hfi
  rw [hH.2.2.2.2.2.1] at hIH
  rw [hfU] at hIf
  set k := fun z => invFunOn H (ball 0 1) (f z) with hk
  set k' := fun z => invFunOn f (ball 0 1) (H z) with hk'
  have hHmem : ∀ z ∈ ball (0:ℂ) 1, H z ∈ S0.U := fun z hz => by
    rw [← hH.2.2.2.2.2.1]; exact mem_image_of_mem _ hz
  have hHk : ∀ z ∈ ball (0:ℂ) 1, k z ∈ ball (0:ℂ) 1 ∧ H (k z) = f z := fun z hz => by
    have h1 : ∃ w ∈ ball (0:ℂ) 1, H w = f z := by
      have := (hpt z hz).2
      rwa [← hH.2.2.2.2.2.1] at this
    exact ⟨invFunOn_mem h1, invFunOn_eq h1⟩
  have hfk' : ∀ z ∈ ball (0:ℂ) 1, k' z ∈ ball (0:ℂ) 1 ∧ f (k' z) = H z := fun z hz => by
    have h1 : ∃ w ∈ ball (0:ℂ) 1, f w = H z := by
      have := hHmem z hz
      rwa [← hfU] at this
    exact ⟨invFunOn_mem h1, invFunOn_eq h1⟩
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    hIH.2.comp hfd fun z hz => (hpt z hz).2
  have hk'd : DifferentiableOn ℂ k' (ball 0 1) := hIf.2.comp hH.2.2.1 hHmem
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by
    refine hHi (hHk 0 h00).1 h00 ?_
    rw [(hHk 0 h00).2, hf0, hH.2.2.2.1]
  have hk'0 : k' 0 = 0 := by
    refine hfi (hfk' 0 h00).1 h00 ?_
    rw [(hfk' 0 h00).2, hf0, hH.2.2.2.1]
  have hkk : ∀ z ∈ ball (0:ℂ) 1, k' (k z) = z := fun z hz => by
    have h1 := hHk z hz
    refine hfi (hfk' _ h1.1).1 hz ?_
    rw [(hfk' _ h1.1).2, h1.2]
  have hnorm : ∀ z ∈ ball (0:ℂ) 1, ‖k z‖ = ‖z‖ := by
    intro z hz
    have hz1 := mem_ball_zero_iff.1 hz
    have hle : ‖k z‖ ≤ ‖z‖ := Complex.norm_le_norm_of_mapsTo_ball hkd
      (fun w hw => ball_subset_closedBall (hHk w hw).1) hk0 hz1
    have hge : ‖k' (k z)‖ ≤ ‖k z‖ := Complex.norm_le_norm_of_mapsTo_ball hk'd
      (fun w hw => ball_subset_closedBall (hfk' w hw).1) hk'0
      (mem_ball_zero_iff.1 (hHk z hz).1)
    rw [hkk z hz] at hge
    exact le_antisymm hle hge
  set q := dslope k 0 with hq
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hkd
  have hqk : ∀ z, k z = q z * z := fun z => by
    have := sub_smul_dslope k 0 z
    rw [sub_zero, hk0, sub_zero, smul_eq_mul] at this
    rw [hq, mul_comm, this]
  have hq1 : ∀ z ∈ ball (0:ℂ) 1, z ≠ 0 → ‖q z‖ = 1 := fun z hz h => by
    have h1 := hnorm z hz
    rw [hqk z, norm_mul] at h1
    exact (mul_eq_right₀ (norm_ne_zero_iff.2 h)).1 h1
  have hqle : ∀ z ∈ ball (0:ℂ) 1, ‖q z‖ ≤ 1 := by
    intro z hz
    by_cases h : z = 0
    · subst h
      have hc : Tendsto (fun w => ‖q w‖) (𝓝[≠] 0) (𝓝 ‖q 0‖) :=
        ((hqd.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)).norm.tendsto).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto hc ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos),
        self_mem_nhdsWithin] with w hw hw0
      exact (hq1 w hw hw0).le
    · exact (hq1 z hz h).le
  have hhalf : (1/2 : ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hhalfq : ‖q (1/2)‖ = 1 := hq1 _ hhalf (by norm_num)
  have hconst : EqOn q (const ℂ (q (1/2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hbc isOpen_ball hqd hhalf fun z hz => by
      show ‖q z‖ ≤ ‖q (1/2)‖
      rw [hhalfq]; exact hqle z hz
  set c := q (1/2) with hc
  have hfH : EqOn f (fun z => H (c * z)) (ball 0 1) := fun z hz => by
    have h1 : q z = c := hconst hz
    rw [← (hHk z hz).2, hqk z, h1]
  have hdf : deriv f 0 = deriv H 0 * c := by
    rw [(hfH.eventuallyEq_of_mem (ball_mem_nhds _ one_pos)).deriv_eq]
    have h1 : HasDerivAt H (deriv H 0) (c * 0) := by
      rw [mul_zero]
      exact (hH.2.2.1.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have h2 := h1.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_mul c)
    rw [mul_one] at h2
    exact h2.deriv
  have hc1 : c = 1 := by
    have hpos := Complex.lt_def.1 hH.2.2.2.2.1
    simp only [Complex.zero_re, Complex.zero_im] at hpos
    have e1 : (deriv f 0).re = (deriv H 0).re * c.re := by
      rw [hdf, Complex.mul_re, ← hpos.2]; ring
    have e2 : (deriv f 0).im = (deriv H 0).re * c.im := by
      rw [hdf, Complex.mul_im, ← hpos.2]; ring
    have hcim : c.im = 0 := by
      have := e2 ▸ him
      exact (mul_eq_zero.1 this).resolve_left hpos.1.ne'
    have hcre : 0 < c.re := (mul_pos_iff_of_pos_left hpos.1).1 (e1 ▸ hre)
    have hce : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
    have : c.re = 1 := by
      have h1 := hhalfq
      rw [hce, Complex.norm_real, Real.norm_of_nonneg hcre.le] at h1
      exact h1
    rw [hce, this, Complex.ofReal_one]
  have hball : EqOn (fun z => F (pt z)) (fun z => pt (H z)) (ball 0 1) := fun z hz => by
    have h1 := hfH hz
    rw [hc1] at h1
    simp only [one_mul] at h1
    show F (pt z) = pt (H z)
    rw [← (hpt z hz).1, h1]
  have h1 : ContinuousOn (fun z => F (pt z)) (closedBall 0 1) :=
    hF.2.comp OnePoint.continuous_coe.continuousOn fun u hu => by
      rw [Slit.closure_disc]; exact mem_image_of_mem _ hu
  have h2 : ContinuousOn (fun z => pt (H z)) (closedBall 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn hH.1
  exact hball.of_subset_closure h1 h2 ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])

/-- The inverse of `diskChart` as used in the records. -/
lemma chart_inverse {p : ℂ} (hp : p ∈ S0.U) :
    localCoord (InverseOn outer.diskChart disc) p = G p := by
  have h := diskChart_spec
  have hu := chart_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1
  obtain ⟨hG1, hG2⟩ := H_G hp
  have hex : ∃ x, x ∈ disc ∧ outer.diskChart x = pt p :=
    ⟨pt (G p), mem_image_of_mem _ hG1, by rw [hu _ (ball_subset_closedBall hG1), hG2]⟩
  have hs := Classical.epsilon_spec hex
  obtain ⟨z, hz, e⟩ := hs.1
  have h2 := hs.2
  rw [← e, hu z (ball_subset_closedBall hz)] at h2
  have h3 : z = G p := by
    rw [← OnePoint.coe_injective h2, G_H (ball_subset_closedBall hz)]
  show value (InverseOn outer.diskChart disc (pt p)) = G p
  unfold InverseOn
  rw [← e, h3]
  rfl

/-! ## The annular cut -/

lemma exists_c : ∃ c : ℂ, ‖c‖ = 1 ∧ S0.γ c = H 1 := by
  have h1 : H 1 ∈ S0.γ '' sphere 0 1 := by
    rw [← H_spec.2.2.2.2.2.2]
    exact mem_image_of_mem _ (by simp)
  obtain ⟨c, hc, e⟩ := h1
  exact ⟨c, mem_sphere_zero_iff_norm.1 hc, e⟩

def c0 : ℂ := Classical.choose exists_c

lemma c0_spec : ‖c0‖ = 1 ∧ S0.γ c0 = H 1 := Classical.choose_spec exists_c

def cA : Set ℂ := {z | 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

lemma closure_ann : closure Slit.ann = cA := by
  refine Subset.antisymm (closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (isCompact_cA _ _).isClosed) fun z hz => ?_
  have hz0 : ‖z‖ ≠ 0 := by
    intro h
    have := hz.1
    rw [h] at this
    norm_num at this
  set e : ℂ := z / (‖z‖ : ℂ) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hz0]
  have h1 : ‖z‖ ∈ closure (Ioo (1/2 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨hz.1, hz.2⟩
  have h2 : MapsTo (fun r : ℝ => (r:ℂ) * e) (Ioo (1/2 : ℝ) 1) Slit.ann := by
    intro r hr
    have : ‖(r:ℂ) * e‖ = r := by
      rw [norm_mul, hen, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (by norm_num) hr.1.le)]
    exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  have h3 : Continuous (fun r : ℝ => (r:ℂ) * e) := Complex.continuous_ofReal.mul continuous_const
  have h4 : (‖z‖:ℂ) * e ∈ closure Slit.ann := h2.closure h3 h1
  have h5 : (‖z‖ : ℂ) * e = z := by
    rw [he, mul_div_cancel₀]
    exact_mod_cast hz0
  rwa [h5] at h4

lemma closure_pt_ann : closure (pt '' Slit.ann) = pt '' cA := by
  have h1 : IsCompact (closure Slit.ann) := by rw [closure_ann]; exact isCompact_cA _ _
  have h2 := image_closure_of_isCompact h1 (f := pt) OnePoint.continuous_coe.continuousOn
  rw [closure_ann] at h2
  exact h2.symm

open Classical in
def Fm (κ : ℂ) : SphereMap := fun x =>
  if x ∈ closure (pt '' Slit.ann) then S0.h ((1/2) * κ / value x) else pole

lemma norm_in {κ z : ℂ} (hκ : ‖κ‖ = 1) : ‖(1/2) * κ / z‖ = (1/2) / ‖z‖ := by
  rw [norm_div, norm_mul, hκ]; norm_num

lemma in_cA {κ z : ℂ} (hκ : ‖κ‖ = 1) (hz : z ∈ cA) : (1/2) * κ / z ∈ cA := by
  have h0 : (0:ℝ) < ‖z‖ := lt_of_lt_of_le (by norm_num) hz.1
  show 1/2 ≤ ‖_‖ ∧ ‖_‖ ≤ 1
  rw [norm_in hκ, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith [hz.1, hz.2]

lemma in_ann {κ z : ℂ} (hκ : ‖κ‖ = 1) (hz : z ∈ Slit.ann) : (1/2) * κ / z ∈ Slit.ann := by
  have h0 : (0:ℝ) < ‖z‖ := lt_trans (by norm_num) hz.1
  show 1/2 < ‖_‖ ∧ ‖_‖ < 1
  rw [norm_in hκ, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith [hz.1, hz.2]

lemma cA_ne {z : ℂ} (hz : z ∈ cA) : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hz.1)

lemma Fm_pt {κ z : ℂ} (hz : z ∈ cA) : Fm κ (pt z) = S0.h ((1/2) * κ / z) := by
  have : pt z ∈ closure (pt '' Slit.ann) := by
    rw [closure_pt_ann]; exact mem_image_of_mem _ hz
  unfold Fm
  rw [if_pos this]
  rfl

lemma ann_cA : Slit.ann ⊆ cA := fun _ h => ⟨h.1.le, h.2.le⟩

lemma cA_ball : cA ⊆ closedBall (0:ℂ) 1 := fun _ h => mem_closedBall_zero_iff.2 h.2

lemma isOpen_ann : IsOpen Slit.ann := isOpen_A _ _

lemma isPreconnected_ann : IsPreconnected Slit.ann := isPreconnected_A (by norm_num)

lemma ann_nonempty : Slit.ann.Nonempty :=
  ⟨((3/4 : ℝ) : ℂ), by
    show 1/2 < ‖_‖ ∧ ‖_‖ < 1
    rw [Complex.norm_real]; norm_num⟩

def R : Set Sph := S0.h '' Slit.ann

lemma pt_value_R {x : Sph} (hx : x ∈ R) : pt (value x) = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact S0.pt_value_h hu.2.le (Slit.ann_ne hu)

lemma value_R_mem_U {x : Sph} (hx : x ∈ R) : value x ∈ S0.U := by
  show pt (value x) ∈ S0.Ω
  rw [pt_value_R hx]
  exact S0.ann_subset hx

lemma g_diff {u : ℂ} (hu : u ∈ Slit.ann) : DifferentiableAt ℂ (localCoord S0.g) u :=
  S0.ext.1.2.2.2.2 u (mem_image_of_mem _ (Slit.ann_ball hu))
    (S0.h_ne_pole hu.2.le (Slit.ann_ne hu))

lemma continuousOn_hcA : ContinuousOn S0.h cA := S0.continuousOn_h.mono cA_ball

lemma isOpen_R : IsOpen R := by
  have e : R = S0.Ω ∩ S0.V := by
    refine Subset.antisymm (fun x hx => ⟨S0.ann_subset hx, ?_⟩) fun x hx => ?_
    · obtain ⟨u, hu, rfl⟩ := hx
      exact S0.mapsTo_h (Slit.ann_ball hu)
    · have h1 := hx.1
      rw [S0.Ω_eq] at h1
      exact h1.resolve_left fun h => h hx.2
  rw [e]
  exact S0.isOpen_Ω.inter S0.isOpen_V

lemma isRegion_R : IsRegion R :=
  ⟨isOpen_R, IsConnected.image ⟨ann_nonempty, isPreconnected_ann⟩ _
    (S0.continuousOn_h.mono (Slit.ann_ball.trans ball_subset_closedBall))⟩

lemma Fm_extended {κ : ℂ} (hκ : ‖κ‖ = 1) : Extended (Fm κ) (pt '' Slit.ann) R := by
  have hcont : ContinuousOn (Fm κ) (closure (pt '' Slit.ann)) := by
    have h1 : ContinuousOn (fun x => S0.h ((1/2) * κ / value x)) (closure (pt '' Slit.ann)) := by
      rw [closure_pt_ann]
      have h2 : ContinuousOn (fun z : ℂ => (1/2) * κ / z) cA :=
        continuousOn_const.div continuousOn_id fun z hz => cA_ne hz
      exact (continuousOn_hcA.comp h2 fun z hz => in_cA hκ hz).comp continuousOn_value_pt
        mapsTo_value_pt
    exact h1.congr fun x hx => if_pos hx
  have hinv : ∀ z ∈ Slit.ann, (1/2) * κ / ((1/2) * κ / z) = z := fun z hz => by
    have hκ0 : κ ≠ 0 := norm_ne_zero_iff.1 (by rw [hκ]; exact one_ne_zero)
    exact div_div_cancel₀ (mul_ne_zero (by norm_num) hκ0)
  refine ⟨⟨isRegion_pt isOpen_ann ⟨ann_nonempty, isPreconnected_ann⟩, isRegion_R,
    ⟨?_, ?_, ?_⟩, hcont.mono subset_closure, ?_⟩, hcont⟩
  · rintro x ⟨z, hz, rfl⟩
    rw [Fm_pt (ann_cA hz)]
    exact mem_image_of_mem _ (in_ann hκ hz)
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ e
    rw [Fm_pt (ann_cA ha), Fm_pt (ann_cA hb)] at e
    have h1 := S0.injOn_h (Slit.ann_ball (in_ann hκ ha)) (Slit.ann_ball (in_ann hκ hb)) e
    have h2 := congrArg (fun w => (1/2) * κ / w) h1
    simp only [hinv a ha, hinv b hb] at h2
    rw [h2]
  · rintro y ⟨u, hu, rfl⟩
    refine ⟨pt ((1/2) * κ / u), mem_image_of_mem _ (in_ann hκ hu), ?_⟩
    rw [Fm_pt (ann_cA (in_ann hκ hu)), hinv u hu]
  · intro z hz _
    obtain ⟨w, hw, e⟩ := hz
    obtain rfl := OnePoint.coe_injective e
    have h1 : localCoord (Fm κ) =ᶠ[𝓝 w] fun z => localCoord S0.g ((1/2) * κ / z) := by
      filter_upwards [isOpen_ann.mem_nhds hw] with z hz
      show value (Fm κ (pt z)) = value (S0.g (pt ((1/2) * κ / z)))
      rw [Fm_pt (ann_cA hz)]
      rfl
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (1/2) * κ / z) w :=
      (differentiableAt_const _).div differentiableAt_id (Slit.ann_ne hw)
    exact ((g_diff (in_ann hκ hw)).comp w h2).congr_of_eventuallyEq h1

def cutOf (f : ℝ) : AnnularCut :=
  ⟨outer, ray.prefixTo 0, 0, Real.log 2, f, f + Real.pi⟩

lemma ring_eq : AnnularCut.ring (Real.log 2) = Slit.ann := by
  unfold AnnularCut.ring Slit.ann A
  rw [Real.exp_neg, Real.exp_log two_pos, inv_eq_one_div]

lemma log2 : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma stub_trace : (ray.prefixTo 0).trace = pt '' S0.K := by
  obtain ⟨f, h1, h2⟩ := N23_1.prefix_trace_raw ray_generated 0
  rw [h1, N4_7Dim.trace_ofRaw, h2]
  rfl

lemma stub_finish : (ray.prefixTo 0).finish = pt (ray.η 0) := by
  obtain ⟨p, h1, h2⟩ := N23_1.prefix_raw_values ray_generated 0
  rw [h1, N4_3Rep.finish_ofRaw, h2]
  congr 1
  simp [N24_5Ray.arcFun]

lemma fill_eq (d : ℝ) : (cutOf d).fill = S0.fill := by
  show (connectedComponentIn (ray.prefixTo 0).traceᶜ pole)ᶜ = S0.fill
  rw [stub_trace]
  rfl

lemma region_eq (d : ℝ) : (cutOf d).region = R := by
  show outer.region \ (cutOf d).fill = R
  rw [outer_region, fill_eq]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨S0.ann_subset hx, fun h => h ?_⟩
  · have h1 := hx.1
    rw [S0.Ω_eq] at h1
    exact h1.resolve_left hx.2
  · obtain ⟨u, hu, rfl⟩ := hx
    exact S0.mapsTo_h (Slit.ann_ball hu)

lemma exp_mem {w : ℂ} (hw : w.re ∈ Ioo 0 (Real.log 2)) :
    Complex.exp (w - (Real.log 2 : ℂ)) ∈ Slit.ann := by
  show 1/2 < ‖_‖ ∧ ‖_‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  constructor
  · have : Real.exp (-Real.log 2) = 1/2 := by
      rw [Real.exp_neg, Real.exp_log two_pos, inv_eq_one_div]
    rw [← this, Real.exp_lt_exp]
    linarith [hw.1]
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith [hw.2]

/-- Points of the strip which tend to a point of its outer edge. -/
lemma strip_neBot (y : ℝ) :
    (𝓝[{w : ℂ | w.re ∈ Ioo 0 (Real.log 2)}] ((Real.log 2 : ℂ) + y * Complex.I)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  set m := Real.log 2 with hm
  have hseq : Tendsto (fun n : ℕ => ((m * (1 - 1/((n:ℝ)+2)) : ℝ) : ℂ) + y * Complex.I) atTop
      (𝓝 (((m * (1 - 0) : ℝ) : ℂ) + y * Complex.I)) := by
    refine Tendsto.add_const _ ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)))
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (this.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp, Nat.cast_add]
    norm_num [add_assoc]
  rw [sub_zero, mul_one] at hseq
  refine mem_closure_of_tendsto hseq (Eventually.of_forall fun n => ?_)
  have h2 : (2:ℝ) ≤ n + 2 := by have := (n.cast_nonneg : (0:ℝ) ≤ n); linarith
  have h3 : 1/((n:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : 0 < 1/((n:ℝ)+2) := by positivity
  show (((m * (1 - 1/((n:ℝ)+2)) : ℝ) : ℂ) + y * Complex.I).re ∈ Ioo 0 m
  have : (((m * (1 - 1/((n:ℝ)+2)) : ℝ) : ℂ) + y * Complex.I).re = m * (1 - 1/((n:ℝ)+2)) := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [this]
  exact ⟨mul_pos log2 (by linarith), mul_lt_of_lt_one_right log2 (by linarith)⟩

/-- The outer edge: the disk angle read along the strip, for the map `Fm κ`. -/
lemma edge_tendsto {κ : ℂ} (hκ : ‖κ‖ = 1) (y : ℝ) :
    Tendsto (fun w : ℂ => G (value (Fm κ (pt (Complex.exp (w - (Real.log 2 : ℂ)))))))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 (Real.log 2)}] ((Real.log 2 : ℂ) + y * Complex.I))
      (𝓝 (G (S0.γ (κ / cis y)))) := by
  set Φ := fun z : ℂ => value (S0.h ((1/2) * κ / z)) with hΦ
  have hΦc : ContinuousOn Φ cA := by
    have h2 : ContinuousOn (fun z : ℂ => (1/2) * κ / z) cA :=
      continuousOn_const.div continuousOn_id fun z hz => cA_ne hz
    have h3 : ContinuousOn value {x : Sph | x ≠ pole} := fun x hx => by
      cases x using OnePoint.rec with
      | infty => exact (hx rfl).elim
      | coe w =>
        exact ((OnePoint.continuousAt_coe (f := value)).2 continuousAt_id).continuousWithinAt
    refine h3.comp (continuousOn_hcA.comp h2 fun z hz => in_cA hκ hz) fun z hz => ?_
    exact S0.h_ne_pole (in_cA hκ hz).2 (cA_ne (in_cA hκ hz))
  have hHc : IsClosed (H '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn H_spec.1).isClosed
  have hΦm : MapsTo Φ cA (H '' closedBall 0 1) := by
    have h1 : MapsTo Φ Slit.ann (H '' closedBall 0 1) := fun z hz => by
      have h2 : Φ z ∈ S0.U := value_R_mem_U (mem_image_of_mem _ (in_ann hκ hz))
      rw [← H_spec.2.2.2.2.2.1] at h2
      exact image_mono ball_subset_closedBall h2
    have h3 := h1.closure_of_continuousOn (closure_ann.symm ▸ hΦc)
    rwa [closure_ann, hHc.closure_eq] at h3
  have hGc : ContinuousOn G (H '' closedBall 0 1) :=
    continuousOn_invFunOn' (isCompact_closedBall _ _) H_spec.1 H_spec.2.1
  have hcomp : ContinuousOn (fun z => G (Φ z)) cA := hGc.comp hΦc hΦm
  set e := fun w : ℂ => Complex.exp (w - (Real.log 2 : ℂ)) with he
  set w0 := (Real.log 2 : ℂ) + y * Complex.I with hw0
  have he0 : e w0 = cis y := by
    show Complex.exp (w0 - _) = Complex.exp ((y:ℂ) * Complex.I)
    rw [hw0, add_sub_cancel_left]
  have hmem : cis y ∈ cA := by
    show 1/2 ≤ ‖_‖ ∧ ‖_‖ ≤ 1
    rw [norm_cis']; norm_num
  have h1 : Tendsto e (𝓝[{w : ℂ | w.re ∈ Ioo 0 (Real.log 2)}] w0) (𝓝[cA] (cis y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← he0]
      exact ((continuous_id.sub continuous_const).cexp.tendsto w0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ann_cA (exp_mem hw)
  have h2 := (hcomp _ hmem).tendsto.comp h1
  have h3 : (1/2) * κ / cis y = ((1/2 : ℝ) : ℂ) * (κ / cis y) := by
    push_cast; ring
  have h4 : Φ (cis y) = S0.γ (κ / cis y) := by
    show value (S0.h ((1/2) * κ / cis y)) = value (S0.h (((1/2 : ℝ) : ℂ) * (κ / cis y)))
    rw [h3]
  rw [h4] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  show G (value (S0.h ((1/2) * κ / e w))) = G (value (Fm κ (pt (e w))))
  rw [Fm_pt (ann_cA (exp_mem hw))]

/-- The logarithmic disk coordinate of a cut whose map is `f`, inside the strip. -/
lemma diskLog_eq (d : ℝ) {f : SphereMap} (hf : ∀ z ∈ Slit.ann, f (pt z) ∈ R) {w : ℂ}
    (hw : w.re ∈ Ioo 0 (Real.log 2)) :
    localCoord (InverseOn (cutOf d).outer.diskChart disc)
      (value (f (pt (Complex.exp (w - (Real.log 2 : ℂ))))))
      = G (value (f (pt (Complex.exp (w - (Real.log 2 : ℂ)))))) :=
  chart_inverse (value_R_mem_U (hf _ (exp_mem hw)))

lemma Fm_mem {κ : ℂ} (hκ : ‖κ‖ = 1) : ∀ z ∈ Slit.ann, Fm κ (pt z) ∈ R := fun z hz => by
  rw [Fm_pt (ann_cA hz)]
  exact mem_image_of_mem _ (in_ann hκ hz)

lemma Fm_tendsto (d : ℝ) {κ : ℂ} (hκ : ‖κ‖ = 1) (y : ℝ) :
    Tendsto (fun w : ℂ => localCoord (InverseOn (cutOf d).outer.diskChart disc)
        (value (Fm κ (pt (Complex.exp (w - (Real.log 2 : ℂ)))))))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 (Real.log 2)}] ((Real.log 2 : ℂ) + y * Complex.I))
      (𝓝 (G (S0.γ (κ / cis y)))) := by
  refine (edge_tendsto hκ y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (diskLog_eq d (Fm_mem hκ) hw).symm

lemma G_c0 : G (S0.γ c0) = 1 := by
  rw [c0_spec.2]
  exact G_H (by simp)

/-- The three properties by which `map` is chosen. -/
def MapSpec (d : ℝ) (f : SphereMap) :=
  Extended f (pt '' AnnularCut.ring (cutOf d).modulus) (cutOf d).region ∧
    Tendsto (fun w : ℂ => localCoord (InverseOn (cutOf d).outer.diskChart disc)
        (value (f (pt (Complex.exp (w-((cutOf d).modulus : ℂ)))))))
      (𝓝[(cutOf d).openStrip] ((cutOf d).modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring (cutOf d).modulus), f z = pole

lemma Fm_spec (d : ℝ) : MapSpec d (Fm c0) := by
  have hκ := c0_spec.1
  refine ⟨?_, ?_, ?_⟩
  · show Extended (Fm c0) (pt '' AnnularCut.ring (Real.log 2)) (cutOf d).region
    rw [ring_eq, region_eq]
    exact Fm_extended hκ
  · have h := Fm_tendsto d hκ 0
    have e1 : cis 0 = 1 := by simp [cis]
    rw [e1, div_one, G_c0] at h
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h
  · intro z hz
    refine if_neg ?_
    have : z ∉ closure (pt '' AnnularCut.ring (Real.log 2)) := hz
    rwa [ring_eq] at this

/-- The normalization at the outer edge fixes the map. -/
lemma map_unique (d : ℝ) {f : SphereMap} (hf : MapSpec d f) : f = Fm c0 := by
  obtain ⟨hext, htend, hpole⟩ := hf
  have hext' : Extended f (pt '' Slit.ann) R := by
    have : Extended f (pt '' AnnularCut.ring (Real.log 2)) (cutOf d).region := hext
    rwa [ring_eq, region_eq] at this
  have hpole' : ∀ z ∉ closure (pt '' Slit.ann), f z = pole := fun z hz => by
    refine hpole z ?_
    show z ∉ closure (pt '' AnnularCut.ring (Real.log 2))
    rwa [ring_eq]
  have hfR : ∀ z ∈ Slit.ann, f (pt z) ∈ R := fun z hz =>
    hext'.1.2.2.1.mapsTo (mem_image_of_mem _ hz)
  set v := fun z => value (f (pt z)) with hv
  set k := fun u => value (S0.h u) with hk
  have hpt : ∀ z ∈ Slit.ann, pt (v z) = f (pt z) := fun z hz => pt_value_R (hfR z hz)
  have hkpt : ∀ u ∈ Slit.ann, pt (k u) = S0.h u := fun u hu =>
    S0.pt_value_h hu.2.le (Slit.ann_ne hu)
  have hvd : DifferentiableOn ℂ v Slit.ann := fun z hz => by
    refine (hext'.1.2.2.2.2 z (mem_image_of_mem _ hz) fun e => ?_).differentiableWithinAt
    rw [← hpt z hz] at e
    exact OnePoint.coe_ne_infty _ e
  have hkd : DifferentiableOn ℂ k Slit.ann := fun u hu => (g_diff hu).differentiableWithinAt
  have hvi : InjOn v Slit.ann := fun a ha b hb e => by
    have h1 : f (pt a) = f (pt b) := by rw [← hpt a ha, ← hpt b hb, e]
    exact OnePoint.coe_injective
      (hext'.1.2.2.1.injOn (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h1)
  have hki : InjOn k Slit.ann := fun a ha b hb e => by
    have h1 : S0.h a = S0.h b := by rw [← hkpt a ha, ← hkpt b hb, e]
    exact S0.injOn_h (Slit.ann_ball ha) (Slit.ann_ball hb) h1
  have hvk : ∀ z ∈ Slit.ann, ∃ u ∈ Slit.ann, k u = v z := fun z hz => by
    obtain ⟨u, hu, e⟩ := hfR z hz
    exact ⟨u, hu, by show value (S0.h u) = value (f (pt z)); rw [e]⟩
  have hkv : ∀ u ∈ Slit.ann, ∃ z ∈ Slit.ann, v z = k u := fun u hu => by
    have h1 : S0.h u ∈ R := mem_image_of_mem _ hu
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hext'.1.2.2.1.surjOn h1
    exact ⟨z, hz, by show value (f (pt z)) = value (S0.h u); rw [e]⟩
  have hn := nontrivial_of_open isOpen_ann ann_nonempty
  have hIv := inv_diff isOpen_ann isPreconnected_ann hn hvd hvi
  have hIk := inv_diff isOpen_ann isPreconnected_ann hn hkd hki
  set uu := fun z => invFunOn k Slit.ann (v z) with huu
  have huum : ∀ z ∈ Slit.ann, uu z ∈ Slit.ann ∧ k (uu z) = v z := fun z hz =>
    ⟨invFunOn_mem (hvk z hz), invFunOn_eq (hvk z hz)⟩
  set ψ := fun z : ℂ => (1/2) * (1:ℂ) / uu z with hψ
  set φ := fun w : ℂ => invFunOn v Slit.ann (k ((1/2) * (1:ℂ) / w)) with hφ
  have h1n : ‖(1:ℂ)‖ = 1 := norm_one
  have hinv : ∀ z ∈ Slit.ann, (1/2) * (1:ℂ) / ((1/2) * (1:ℂ) / z) = z := fun z _ =>
    div_div_cancel₀ (by norm_num)
  have hφ1 : ∀ w ∈ Slit.ann, φ w ∈ Slit.ann ∧ v (φ w) = k ((1/2) * (1:ℂ) / w) := fun w hw =>
    ⟨invFunOn_mem (hkv _ (in_ann h1n hw)), invFunOn_eq (hkv _ (in_ann h1n hw))⟩
  have huud : DifferentiableOn ℂ uu Slit.ann := hIk.2.comp hvd fun z hz => by
    obtain ⟨u, hu, e⟩ := hvk z hz
    exact ⟨u, hu, e⟩
  have hψd : DifferentiableOn ℂ ψ Slit.ann :=
    (differentiableOn_const _).div huud fun z hz => Slit.ann_ne (huum z hz).1
  have hψm : MapsTo ψ Slit.ann Slit.ann := fun z hz => in_ann h1n (huum z hz).1
  have hφm : MapsTo φ Slit.ann Slit.ann := fun w hw => (hφ1 w hw).1
  have hφc : ContinuousOn φ Slit.ann := by
    have h2 : ContinuousOn (fun w : ℂ => (1/2) * (1:ℂ) / w) Slit.ann :=
      continuousOn_const.div continuousOn_id fun w hw => Slit.ann_ne hw
    refine hIv.2.continuousOn.comp (hkd.continuousOn.comp h2 fun w hw => in_ann h1n hw)
      fun w hw => ?_
    obtain ⟨z, hz, e⟩ := hkv _ (in_ann h1n hw)
    exact ⟨z, hz, e⟩
  have hr : ∀ w ∈ Slit.ann, ψ (φ w) = w := fun w hw => by
    have h2 := hφ1 w hw
    have h3 := huum _ h2.1
    have h4 : uu (φ w) = (1/2) * (1:ℂ) / w :=
      hki h3.1 (in_ann h1n hw) (h3.2.trans h2.2)
    show (1/2) * (1:ℂ) / uu (φ w) = w
    rw [h4, hinv w hw]
  have hl : ∀ z ∈ Slit.ann, φ (ψ z) = z := fun z hz => by
    have h2 := hφ1 _ (hψm hz)
    refine hvi h2.1 hz (h2.2.trans ?_)
    show k ((1/2) * (1:ℂ) / ((1/2) * (1:ℂ) / uu z)) = v z
    rw [hinv _ (huum z hz).1]
    exact (huum z hz).2
  -- the sequence at the outer edge
  set m := Real.log 2 with hm
  set wn := fun n : ℕ => ((m * (1 - 1/((n:ℝ)+2)) : ℝ) : ℂ) with hwn
  set zn := fun n : ℕ => Complex.exp (wn n - (m:ℂ)) with hzn
  have hfrac : Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (this.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp, Nat.cast_add]
    norm_num [add_assoc]
  have hwm : Tendsto wn atTop (𝓝 (m:ℂ)) := by
    have h2 : Tendsto (fun n : ℕ => m * (1 - 1/((n:ℝ)+2))) atTop (𝓝 (m * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hfrac)
    rw [sub_zero, mul_one] at h2
    exact (Complex.continuous_ofReal.tendsto _).comp h2
  have hws : ∀ n, (wn n).re ∈ Ioo 0 m := fun n => by
    have h2 : (2:ℝ) ≤ n + 2 := by have := (n.cast_nonneg : (0:ℝ) ≤ n); linarith
    have h3 : 1/((n:ℝ)+2) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
    have h4 : 0 < 1/((n:ℝ)+2) := by positivity
    rw [hwn]
    simp only [Complex.ofReal_re]
    exact ⟨mul_pos log2 (by linarith), mul_lt_of_lt_one_right log2 (by linarith)⟩
  have hzm : ∀ n, zn n ∈ Slit.ann := fun n => exp_mem (hws n)
  have hz1 : Tendsto zn atTop (𝓝 1) := by
    have h2 := ((continuous_id.sub (continuous_const : Continuous fun _ : ℂ => (m:ℂ))).cexp.tendsto
      (m:ℂ)).comp hwm
    have e1 : (1:ℂ) = Complex.exp ((m:ℂ) - (m:ℂ)) := by rw [sub_self, Complex.exp_zero]
    rw [e1]
    exact h2
  have hG1 : Tendsto (fun n => G (v (zn n))) atTop (𝓝 1) := by
    have h2 : Tendsto wn atTop (𝓝[(cutOf d).openStrip] (m:ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hwm, Eventually.of_forall hws⟩
    refine (htend.comp h2).congr fun n => ?_
    exact diskLog_eq d hfR (hws n)
  have hvU : ∀ n, v (zn n) ∈ S0.U := fun n => value_R_mem_U (hfR _ (hzm n))
  have hvlim : Tendsto (fun n => v (zn n)) atTop (𝓝 (H 1)) := by
    have h2 : Tendsto (fun n => G (v (zn n))) atTop (𝓝[closedBall (0:ℂ) 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hG1, Eventually.of_forall fun n =>
        ball_subset_closedBall (H_G (hvU n)).1⟩
    exact ((H_spec.1 1 (by simp)).tendsto.comp h2).congr fun n => (H_G (hvU n)).2
  have hc := c0_spec
  set u0 : ℂ := (1/2) * c0 with hu0
  have hu0n : ‖u0‖ = 1/2 := by
    rw [hu0, norm_mul, hc.1]; norm_num
  have hku0 : k u0 = H 1 := by
    rw [← hc.2]
    show value (S0.h u0) = value (S0.h (((1/2 : ℝ) : ℂ) * c0))
    rw [hu0]
    congr 2
    push_cast; ring
  have hu0cA : u0 ∈ cA := ⟨hu0n.ge, hu0n.le.trans (by norm_num)⟩
  have hkc : ContinuousOn k cA := by
    have h3 : ContinuousOn value {x : Sph | x ≠ pole} := fun x hx => by
      cases x using OnePoint.rec with
      | infty => exact (hx rfl).elim
      | coe w =>
        exact ((OnePoint.continuousAt_coe (f := value)).2 continuousAt_id).continuousWithinAt
    exact h3.comp continuousOn_hcA fun u hu => S0.h_ne_pole hu.2 (cA_ne hu)
  have hulim : Tendsto (fun n => uu (zn n)) atTop (𝓝 u0) := by
    have hmem : ∀ n, uu (zn n) ∈ cA := fun n => ann_cA (huum _ (hzm n)).1
    refine (isCompact_cA _ _).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall hmem) fun y hy hcl => ?_
    obtain ⟨φ', hφ', hlim⟩ := MapClusterPt.tendsto_subseq hcl
    have h1 : Tendsto (fun n => k (uu (zn (φ' n)))) atTop (𝓝 (k y)) :=
      (hkc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun n => hmem _⟩)
    have h2 : Tendsto (fun n => k (uu (zn (φ' n)))) atTop (𝓝 (H 1)) :=
      (hvlim.comp hφ'.tendsto_atTop).congr fun n => ((huum _ (hzm _)).2).symm
    have h3 : k y = k u0 := by rw [tendsto_nhds_unique h1 h2, hku0]
    have h4 : S0.h y = S0.h u0 := by
      rw [← S0.pt_value_h hy.2 (cA_ne hy), ← S0.pt_value_h hu0cA.2 (cA_ne hu0cA)]
      exact congrArg pt h3
    have h5 : u0 ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by rw [hu0n]; norm_num)
    have h6 : y ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff]
      refine hy.2.lt_of_ne fun e => ?_
      exact S0.sphere_notMem_V e (h4 ▸ S0.mapsTo_h h5)
    exact S0.injOn_h h6 h5 h4
  have hψ1 : Tendsto (fun n => ‖ψ (zn n)‖) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => (1/2) / ‖uu (zn n)‖) atTop (𝓝 ((1/2) / ‖u0‖)) :=
      tendsto_const_nhds.div hulim.norm (by rw [hu0n]; norm_num)
    rw [hu0n, div_self (by norm_num : (1/2:ℝ) ≠ 0)] at h2
    exact h2.congr fun n => (norm_in h1n).symm
  have hzn1 : Tendsto (fun n => ‖zn n‖) atTop (𝓝 1) := by
    have := hz1.norm
    rwa [norm_one] at this
  obtain ⟨κ, hκ, hrot⟩ := annulus_rotation (by norm_num : (0:ℝ) < 1/2) (by norm_num) hψd hψm
    hφm hφc hr hl zn hzm hzn1 hψ1
  have hκ0 : κ ≠ 0 := norm_ne_zero_iff.1 (by rw [hκ]; exact one_ne_zero)
  have hκ' : ‖κ⁻¹‖ = 1 := by rw [norm_inv, hκ, inv_one]
  have hfF : ∀ z ∈ Slit.ann, f (pt z) = Fm κ⁻¹ (pt z) := fun z hz => by
    have h2 := hrot z hz
    have h3 := huum z hz
    have hz0 := Slit.ann_ne hz
    have h4 : uu z = (1/2) * κ⁻¹ / z := by
      have h5 : (1/2) * (1:ℂ) / uu z = κ * z := h2
      have h6 := Slit.ann_ne h3.1
      rw [div_eq_iff h6] at h5
      rw [eq_div_iff hz0]
      have h7 : uu z * z = κ⁻¹ * (κ * z * uu z) := by field_simp
      rw [h7, ← h5]; ring
    rw [Fm_pt (ann_cA hz), ← h4, ← hkpt _ h3.1, h3.2, hpt z hz]
  have hfeq : f = Fm κ⁻¹ := by
    funext x
    by_cases hx : x ∈ closure (pt '' Slit.ann)
    · have h2 : EqOn f (Fm κ⁻¹) (pt '' Slit.ann) := by
        rintro y ⟨z, hz, rfl⟩
        exact hfF z hz
      exact h2.of_subset_closure hext'.2 (Fm_extended hκ').2 subset_closure Subset.rfl hx
    · rw [hpole' x hx]
      exact (if_neg hx).symm
  have h1 : G (S0.γ κ⁻¹) = 1 := by
    have h2 := Fm_tendsto d hκ' 0
    have e1 : cis 0 = 1 := by simp [cis]
    rw [e1, div_one] at h2
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
    rw [← hfeq] at h2
    have : (𝓝[{w : ℂ | w.re ∈ Ioo 0 (Real.log 2)}] ((Real.log 2 : ℂ))).NeBot := by
      have := strip_neBot 0
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using this
    exact tendsto_nhds_unique h2 htend
  have hγ : ∀ u : ℂ, ‖u‖ = 1 → G (S0.γ u) = 1 → u = c0 := fun u hu h => by
    have h2 : S0.γ u ∈ H '' sphere 0 1 := by
      rw [H_spec.2.2.2.2.2.2]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hu)
    obtain ⟨s, hs, e⟩ := h2
    rw [← e, G_H (sphere_subset_closedBall hs)] at h
    refine S0.injOn_γ (mem_sphere_zero_iff_norm.2 hu) (mem_sphere_zero_iff_norm.2 hc.1) ?_
    rw [hc.2, ← e, h]
  rw [hfeq, hγ _ hκ' h1]

lemma map_eq (d : ℝ) : (cutOf d).map = Fm c0 :=
  map_unique d (Classical.epsilon_spec (p := MapSpec d) ⟨Fm c0, Fm_spec d⟩)

/-- The chosen driver: the tip of the stub is read at this height of the inner edge. -/
def drv : ℝ := Complex.arg c0 - ray.w 0

def cut : AnnularCut := cutOf drv

lemma cut_tip : cut.logPoint (cut.driver * Complex.I) = cut.stub.finish := by
  have hκ := c0_spec.1
  have he : Complex.exp ((drv:ℂ) * Complex.I - (Real.log 2 : ℂ)) = (1/2) * cis drv := by
    rw [sub_eq_add_neg, add_comm, Complex.exp_add]
    have : Complex.exp (-(Real.log 2 : ℂ)) = 1/2 := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log two_pos]
      norm_num
    rw [this]
    rfl
  have hmem : (1/2 : ℂ) * cis drv ∈ cA := by
    show 1/2 ≤ ‖_‖ ∧ ‖_‖ ≤ 1
    rw [norm_mul, norm_cis']; norm_num
  have hc : c0 = cis (Complex.arg c0) := by
    have := Complex.norm_mul_exp_arg_mul_I c0
    rw [hκ, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hq : (1/2) * c0 / ((1/2) * cis drv) = cis (ray.w 0) := by
    have h1 : cis drv ≠ 0 := Complex.exp_ne_zero _
    have h2 : cis (ray.w 0) * cis drv = c0 := by
      conv_rhs => rw [hc]
      unfold cis drv
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [div_eq_iff (mul_ne_zero (by norm_num) h1), ← h2]
    ring
  show (cutOf drv).map (pt (Complex.exp ((drv:ℂ) * Complex.I - (Real.log 2 : ℂ))))
    = (ray.prefixTo 0).finish
  rw [map_eq, he, Fm_pt hmem, hq, stub_finish]
  exact ray_atTip.2

lemma ray_η_ne : ray.η cut.time ≠ 0 := by
  change ((N78Ray.pos 0 : ℝ) : ℂ) ≠ 0
  exact_mod_cast (N78Ray.pos_pos 0).ne'

lemma ray_η_once : ray.η cut.time ∉ ray.η '' Iio cut.time := by
  rintro ⟨u, hu, e⟩
  change ((N78Ray.pos u : ℝ) : ℂ) = ((N78Ray.pos 0 : ℝ) : ℂ) at e
  have e1 := Complex.ofReal_injective e
  have hlt : N78Ray.pos u < N78Ray.pos 0 :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hu) (by norm_num)
  exact hlt.ne e1

theorem cut_marked : cut.marked := by
  have hm : cut.map = Fm c0 := map_eq drv
  have hfill : cut.fill = S0.fill := fill_eq drv
  have hκ := c0_spec.1
  have hsep : cut.force - cut.driver = Real.pi := by
    show drv + Real.pi - drv = Real.pi
    ring
  have hext : Extended cut.map (pt '' AnnularCut.ring cut.modulus) cut.region := by
    show Extended cut.map (pt '' AnnularCut.ring (Real.log 2)) (cutOf drv).region
    rw [hm, ring_eq, region_eq]
    exact Fm_extended hκ
  have hdl : ∀ y : ℝ, Tendsto cut.diskLog
      (𝓝[cut.openStrip] ((cut.modulus : ℂ) + y * Complex.I)) (𝓝 (G (S0.γ (c0 / cis y)))) := by
    intro y
    have h := Fm_tendsto drv hκ y
    rw [← hm] at h
    exact h
  refine ⟨outer_good, ?_, ?_, log2, hext, cut_tip, ?_,
    ⟨ray, ray_generated, rfl, readsTip_of_once cut ray_generated rfl log2 hext cut_tip
      ray_η_ne ray_η_once⟩, ?_, ?_, ?_⟩
  · rw [hfill]
    show S0.fill ⊆ outer.region
    rw [outer_region]
    exact S0.fill_subset
  · rw [hfill]
    exact S0.isOpen_V.isClosed_compl.isCompact
  · rw [hsep]
    exact ⟨Real.pi_pos.le, by unfold fullTurn; linarith [Real.pi_pos]⟩
  · have h := hdl 0
    have e1 : cis 0 = 1 := by simp [cis]
    rw [e1, div_one, G_c0] at h
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h
  · exact (Fm_spec drv).2.2 |> fun h => by rw [hm]; exact h
  · intro y hy
    have hn : ‖c0 / cis y‖ = 1 := by rw [norm_div, hκ, norm_cis', div_one]
    have h2 : S0.γ (c0 / cis y) ∈ H '' sphere 0 1 := by
      rw [H_spec.2.2.2.2.2.2]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hn)
    obtain ⟨s, hs, e⟩ := h2
    have hsn := mem_sphere_zero_iff_norm.1 hs
    have hG : G (S0.γ (c0 / cis y)) = s := by
      rw [← e, G_H (sphere_subset_closedBall hs)]
    have hs1 : s ≠ 1 := by
      intro h
      rw [h, ← c0_spec.2] at e
      have h3 := S0.injOn_γ (mem_sphere_zero_iff_norm.2 hn) (mem_sphere_zero_iff_norm.2 hκ) e.symm
      have h4 : cis y = 1 := by
        have h5 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hκ]; exact one_ne_zero)
        have h6 : cis y ≠ 0 := Complex.exp_ne_zero _
        rw [div_eq_iff h6] at h3
        exact mul_left_cancel₀ h5 (by rw [mul_one]; exact h3.symm)
      unfold cis at h4
      obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h4
      have h7 : y = n * (2*Real.pi) := by
        have := congrArg Complex.im hn'
        simpa using this
      have h8 : (0:ℝ) < n := by
        have := hy.1
        rw [h7] at this
        exact (mul_pos_iff_of_pos_right (by positivity)).1 this
      have h9 : (n:ℝ) < 1 := by
        have h10 := hy.2
        unfold fullTurn at h10
        rw [h7] at h10
        exact (mul_lt_iff_lt_one_left (by positivity)).1 h10
      have h11 : (0:ℤ) < n := by exact_mod_cast h8
      have h12 : n < (1:ℤ) := by exact_mod_cast h9
      omega
    have hscis : cis (Complex.arg s) = s := by
      have := Complex.norm_mul_exp_arg_mul_I s
      rwa [hsn, Complex.ofReal_one, one_mul] at this
    have harg : Complex.arg s ≠ 0 := fun h => by
      apply hs1
      rw [← hscis, h]
      simp [cis]
    have ha1 := Complex.neg_pi_lt_arg s
    have ha2 := Complex.arg_le_pi s
    have hπ := Real.pi_pos
    rcases harg.lt_or_gt with h | h
    · refine ⟨Complex.arg s + 2*Real.pi, ⟨by linarith, by unfold fullTurn; linarith⟩, ?_⟩
      have : cis (Complex.arg s + 2*Real.pi) = s := by
        conv_rhs => rw [← hscis]
        unfold cis
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have e2 : Complex.exp (((2*Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          push_cast; exact Complex.exp_two_pi_mul_I
        rw [e2, mul_one]
      rw [this, ← hG]
      exact hdl y
    · refine ⟨Complex.arg s, ⟨h, by unfold fullTurn; linarith⟩, ?_⟩
      rw [hscis, ← hG]
      exact hdl y

lemma cut_separated : cut.separated := by
  have hsep : cut.force - cut.driver = Real.pi := by
    show drv + Real.pi - drv = Real.pi
    ring
  unfold AnnularCut.separated
  rw [hsep]
  exact ⟨Real.pi_pos, by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- Condition (2): there is an annular cut with `marked` and `separated`. -/
theorem exists_marked : ∃ I : AnnularCut, I.marked ∧ I.separated :=
  ⟨cut, cut_marked, cut_separated⟩

end IGBlueprint.Lib.N78_Member
