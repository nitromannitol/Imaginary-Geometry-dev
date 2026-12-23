import IGBlueprint.Lib.N67_2FinBnd
import IGBlueprint.Lib.N47_2FinBanFlo
import InteractingSLE.Foundations.OrientationCrosscut
import InteractingSLE.Spec.Sec4.SpecialSimple

/-!
# Node 68.1: the sides of a band in the closed half-plane

`cross_cases`: a crosscut of the disc from `-1` to `1`, closed by the upper semicircle, winds `0` or `1` times about a point of the disc.
`wall_pos`, `wall_neg`: a band in the closed half-plane from `0` to infinity. The index of the band is one, so a positive real point of one bank lies
on the right bank, and a negative real point on the left bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Orientation InteractingSLE.WangWu
open IGBlueprint.Lib.N33_1Fin (hd)

local notation "I" => unitInterval

/-! ### Crosscuts of the disc -/

section Disc

variable {α : ℝ → ℂ}

/-- A crosscut of the disc from `-1` to `1`. -/
structure Crs (α : ℝ → ℂ) : Prop where
  cont : ContinuousOn α (Icc 0 1)
  zero : α 0 = -1
  one : α 1 = 1
  sub : α '' Icc 0 1 ⊆ closedBall 0 1
  inj : InjOn α (Icc 0 1)

theorem Crs.loop_off (h : Crs α) {z : ℂ} (hz : ‖z‖ < 1) (hn : z ∉ α '' Icc 0 1) : z ∉ crossLoop α '' Icc 0 1 := fun h1 => by
  rcases image_crossLoop_subset h.one h1 with h2 | h2
  · exact hn h2
  · exact hz.ne h2.1

/-- Near a lower point of the circle off the crosscut the winding is zero. -/
theorem Crs.low (h : Crs α) {A : Set ℂ} (hK : IsPreconnected A) (hKD : A ⊆ ball 0 1) (hKα : Disjoint A (α '' Icc 0 1)) {u : ℂ} (hu : u ∈ closure A)
    (hun : ‖u‖ = 1) (hui : u.im < 0) (huα : u ∉ α '' Icc 0 1) {w : ℂ} (hw : w ∈ A) : windNum (crossLoop α) w = 0 := by
  have hγ := continuousOn_crossLoop h.cont h.one
  have hu' : u ∉ crossLoop α '' Icc 0 1 := fun h1 => by
    rcases image_crossLoop_subset h.one h1 with h2 | h2
    · exact huα h2
    · have := h2.2; rw [one_mul] at this; linarith
  obtain ⟨r, hr, hb⟩ := exists_ball_disjoint (isCompact_image_Icc hγ).isClosed hu'
  have hbd : Disjoint (ball u r) (crossLoop α '' Icc 0 1) := disjoint_left.2 fun z hz h1 => by
    have := hb z h1; rw [mem_ball, dist_eq_norm] at hz; linarith
  have hout : Disjoint {w : ℂ | 1 < ‖w‖} (crossLoop α '' Icc 0 1) := disjoint_left.2 fun z hz h1 => by
    have hz' : 1 < ‖z‖ := hz
    rcases image_crossLoop_subset h.one h1 with h2 | h2
    · have := h.sub h2; rw [mem_closedBall, dist_zero_right] at this; linarith
    · rw [h2.1] at hz'; exact lt_irrefl _ hz'
  have hA : Disjoint A (crossLoop α '' Icc 0 1) := disjoint_left.2 fun z hz h1 =>
    h.loop_off (mem_ball_zero_iff.1 (hKD hz)) (disjoint_left.1 hKα hz) h1
  obtain ⟨v, hvA, hv⟩ := Metric.mem_closure_iff.1 hu r hr
  have hw2 : ((1 + r / 2 : ℝ) : ℂ) * u ∈ ball u r := by
    rw [mem_ball, dist_eq_norm, show ((1 + r / 2 : ℝ) : ℂ) * u - u = ((r / 2 : ℝ) : ℂ) * u by push_cast; ring, norm_mul, hun, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hw3 : ((1 + r / 2 : ℝ) : ℂ) * u ∈ {w : ℂ | 1 < ‖w‖} := by
    show 1 < ‖_‖
    rw [norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have h1 : IsPreconnected (A ∪ ball u r) := hK.union v hvA (by rw [mem_ball, dist_comm]; exact hv) (convex_ball u r).isPreconnected
  have h2 : IsPreconnected (A ∪ ball u r ∪ {w : ℂ | 1 < ‖w‖}) := h1.union _ (Or.inr hw2) hw3 isPreconnected_one_lt_norm
  refine windNum_eq_zero_of_isPreconnected hγ (crossLoop_loop h.zero h.one) h2 (fun h3 => not_isBounded_one_lt_norm (h3.subset subset_union_right))
    ((hA.union_left hbd).union_left hout) (Or.inl (Or.inl hw))

/-- **The winding is zero or one.** -/
theorem Crs.cases (h : Crs α) {z : ℂ} (hz : ‖z‖ < 1) (hn : z ∉ α '' Icc 0 1) : windNum (crossLoop α) z = 0 ∨ windNum (crossLoop α) z = 1 := by
  have hcomp : IsCompact (α '' Icc 0 1) := isCompact_image_Icc h.cont
  have hcon : IsConnected (α '' Icc 0 1)ᶜ := by
    have hc : Continuous (fun t : I => α t) := continuousOn_iff_continuous_domRestrict.1 h.cont
    have he : IsEmbedding (fun t : I => α t) := (hc.isClosedEmbedding fun a b hab => Subtype.ext (h.inj a.2 b.2 hab)).isEmbedding
    have e : range (fun t : I => α t) = α '' Icc 0 1 := by
      ext w; constructor
      · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    rw [← e]
    exact InteractingSLE.Sec4.isConnected_compl_of_homeomorph_unitInterval he.toHomeomorph.symm
  have h2 : (2 : ℂ) ∈ (α '' Icc 0 1)ᶜ := fun h1 => by
    have := h.sub h1; rw [mem_closedBall, dist_zero_right] at this; norm_num at this
  obtain ⟨γ, hγ⟩ := (hcomp.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 hcon).joinedIn z hn 2 h2
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 1 ≤ ‖γ.extend t‖} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const γ.continuous_extend.norm)
  have hSn : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [γ.extend_one]; norm_num⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨hτI, hτ⟩ := hSc.csInf_mem hSn hSb
  set τ := sInf S
  have hlt : ∀ t ∈ Ico 0 τ, ‖γ.extend t‖ < 1 := fun t ht => by
    by_contra h1
    exact ht.2.not_ge (csInf_le hSb ⟨⟨ht.1, ht.2.le.trans hτI.2⟩, not_lt.1 h1⟩)
  have h0 : 0 < τ := lt_of_le_of_ne hτI.1 fun e => by
    rw [← e, γ.extend_zero] at hτ; linarith
  have hoff : ∀ t, γ.extend t ∉ α '' Icc 0 1 := fun t => by
    exact hγ (projIcc 0 1 zero_le_one t)
  have hcl : closure (Ico 0 τ) = Icc 0 τ := closure_Ico h0.ne
  have hu : γ.extend τ ∈ closure (γ.extend '' Ico 0 τ) :=
    image_closure_subset_closure_image γ.continuous_extend ⟨τ, hcl ▸ ⟨h0.le, le_rfl⟩, rfl⟩
  have hn1 : ‖γ.extend τ‖ = 1 := le_antisymm (by
    have h3 : closure (γ.extend '' Ico 0 τ) ⊆ closedBall 0 1 := closure_minimal (by
      rintro _ ⟨t, ht, rfl⟩; exact mem_closedBall_zero_iff.2 (hlt t ht).le) isClosed_closedBall
    exact mem_closedBall_zero_iff.1 (h3 hu)) hτ
  have hA : IsPreconnected (γ.extend '' Ico 0 τ) := isPreconnected_Ico.image _ γ.continuous_extend.continuousOn
  have hAD : γ.extend '' Ico 0 τ ⊆ ball 0 1 := by rintro _ ⟨t, ht, rfl⟩; exact mem_ball_zero_iff.2 (hlt t ht)
  have hAα : Disjoint (γ.extend '' Ico 0 τ) (α '' Icc 0 1) := disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hoff t)
  have hzA : z ∈ γ.extend '' Ico 0 τ := ⟨0, ⟨le_rfl, h0⟩, γ.extend_zero⟩
  rcases lt_trichotomy (γ.extend τ).im 0 with h4 | h4 | h4
  · exact Or.inl (h.low hA hAD hAα hu hn1 h4 (hoff τ) hzA)
  · exfalso
    have h5 : (γ.extend τ).re = 1 ∨ (γ.extend τ).re = -1 := by
      have h6 := Complex.sq_norm (γ.extend τ)
      rw [hn1, Complex.normSq_apply, h4] at h6
      exact mul_self_eq_one_iff.1 (by nlinarith)
    rcases h5 with h5 | h5
    · exact hoff τ ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h.one]; exact Complex.ext (by simp [h5]) (by simp [h4])⟩
    · exact hoff τ ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h.zero]; exact Complex.ext (by simp [h5]) (by simp [h4])⟩
  · exact Or.inr (windNum_crossLoop_eq_one_of_mem_closure h.cont h.zero h.one h.sub hA hAD hAα hu hn1 h4 (hoff τ) hzA)

/-- The argument along the crosscut, up to a constant which depends on the point only. -/
theorem Crs.arg {β : ℝ → ℂ} (h : Crs α) (h' : Crs β) {z : ℂ} (hz : ‖z‖ < 1) (hn : z ∉ α '' Icc 0 1) (hn' : z ∉ β '' Icc 0 1) :
    ∃ a b : ℝ → ℝ, (ContinuousOn a I ∧ ∀ t ∈ I, ArgOf (a t) (α t - z)) ∧ (ContinuousOn b I ∧ ∀ t ∈ I, ArgOf (b t) (β t - z)) ∧
      a 1 - a 0 - (b 1 - b 0) = (windNum (crossLoop α) z - windNum (crossLoop β) z) * fullTurn := by
  have key : ∀ {δ : ℝ → ℂ}, Crs δ → z ∉ δ '' Icc 0 1 → ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (L t) = crossLoop δ t - z) ∧ L 1 - L 0 = (windNum (crossLoop δ) z : ℂ) * (2 * π * Complex.I) := fun {δ} hδ hz' => by
    have h1 := continuousOn_crossLoop hδ.cont hδ.one
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1, crossLoop δ t ≠ z := fun t ht e => hδ.loop_off hz hz' ⟨t, ht, e⟩
    obtain ⟨L, l1, l2⟩ := exists_lift h1 h2
    exact ⟨L, l1, l2, windNum_spec h1 h2 (crossLoop_loop hδ.zero hδ.one) l1 l2⟩
  obtain ⟨L, l1, l2, l3⟩ := key h hn
  obtain ⟨M, m1, m2, m3⟩ := key h' hn'
  have hs : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hc := QuantumZipper.FieldLawler.flts_sub_const (isPreconnected_Icc (a := (1 / 2 : ℝ)) (b := 1)) (l1.mono hs) (m1.mono hs)
    (fun t ht => by rw [l2 t (hs ht), m2 t (hs ht), crossLoop_of_ge h.one ht.1, crossLoop_of_ge h'.one ht.1])
    (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
  have hh : ∀ {δ : ℝ → ℂ} {N : ℝ → ℂ}, ContinuousOn N (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (N t) = crossLoop δ t - z) →
      ContinuousOn (fun t => (N (t / 2)).im) I ∧ ∀ t ∈ I, ArgOf (N (t / 2)).im (δ t - z) := fun {δ N} n1 n2 => by
    have hm : ∀ t ∈ I, t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨Complex.continuous_im.comp_continuousOn (n1.comp (by fun_prop) hm), fun t ht => ?_⟩
    have h1 := n2 _ (hm t ht)
    rw [crossLoop_of_le (by linarith [ht.2]), show 2 * (t / 2) = t by ring] at h1
    rw [← h1]
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    rw [Complex.norm_exp, Complex.ofReal_exp]
    unfold cis
    rw [← Complex.exp_add, Complex.re_add_im]
  refine ⟨_, _, hh l1 l2, hh m1 m2, ?_⟩
  have e : (L (1 / 2) - L 0) - (M (1 / 2) - M 0) = ((windNum (crossLoop α) z : ℂ) - windNum (crossLoop β) z) * (2 * π * Complex.I) := by
    rw [sub_mul, ← l3, ← m3]; linear_combination -hc
  have e1 := congrArg Complex.im e
  have e2 : (((windNum (crossLoop α) z : ℂ) - windNum (crossLoop β) z) * (2 * π * Complex.I)).im =
      ((windNum (crossLoop α) z : ℝ) - windNum (crossLoop β) z) * (2 * π) := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [e2] at e1
  unfold fullTurn
  simp only [Complex.sub_im] at e1
  simpa using e1

end Disc

/-! ### The band -/

section Band

open IGBlueprint.Lib.N64_5Fin (Weak weak_of)
open IGBlueprint.Lib.N67_2Fin (band_index)
open IGBlueprint.Lib.N47_2Fin (roundIn_pt roundIn_pole roundIn_zero bijOn_roundIn continuousOn_roundIn dth_roundIn pole_cdisc mem_cdisc mem_chalf across_open open_sub front_rim edge_free disk_closed mem0 mem1)
open IGBlueprint.Lib.N57_2Fin (Is disk_open disk_rim)

variable {Z : BankPair} {X : Curve}

theorem I_memH : Complex.I ∈ H := by show (0:ℝ) < Complex.I.im; simp

theorem rnd_mem {x : Sph} (hx : x ∈ closure half) : roundIn Complex.I x ∈ closure disc := (dth_roundIn I_memH hx).1

theorem rnd_ne {x : Sph} (hx : x ∈ closure half) : roundIn Complex.I x ≠ pole := fun e => pole_cdisc (e ▸ rnd_mem hx)

theorem pt_val {x : Sph} (hx : x ≠ pole) : pt (value x) = x := N47_2Fin.pt_value hx

theorem rnd_inj : InjOn (roundIn Complex.I) (closure half) := fun x hx y hy e => by
  rw [← (dth_roundIn I_memH hx).2, e, (dth_roundIn I_memH hy).2]

theorem val_cont {A : Set Sph} (hA : pole ∉ A) : ContinuousOn value A := fun _ hx =>
  (N59_2Fin.continuousAt_value' fun e => hA (e ▸ hx)).continuousWithinAt

/-- The bank in the disc. -/
def bnk (Z : BankPair) (s : Side) (t : ℝ) : ℂ := value (roundIn Complex.I ((Z s).run t))

theorem bnk_pt (h : Z.closed ⊆ closure half) (s : Side) {t : ℝ} (ht : t ∈ I) : pt (bnk Z s t) = roundIn Complex.I ((Z s).run t) :=
  pt_val (rnd_ne (h (N47_2Fin.walk_closed s (mem_image_of_mem _ ht))))

theorem bnk_crs (h : Is Z X) (h0 : X.start = pole) (h1 : X.finish = pt 0) (s : Side) : Crs (bnk Z s) := by
  have hm : MapsTo (Z s).run I (closure half) := fun t ht => h.sub (N47_2Fin.walk_closed s (mem_image_of_mem _ ht))
  have hw := h.ord.1 s
  refine ⟨?_, ?_, ?_, ?_, fun x hx y hy e => hw.1 hx hy (rnd_inj (hm hx) (hm hy) ?_)⟩
  · refine (val_cont (A := closure disc) pole_cdisc).comp ((continuousOn_roundIn I_memH).comp (N17_2Window.continuous_run _).continuousOn hm) ?_
    exact fun t ht => rnd_mem (hm ht)
  · show value (roundIn Complex.I (Z s).start) = _
    rw [hw.2.1, h1, roundIn_zero I_memH, Complex.arg_I, show 2 * (π / 2) = π by ring]
    show cis π = -1
    unfold cis; exact Complex.exp_pi_mul_I
  · show value (roundIn Complex.I (Z s).finish) = _
    rw [hw.2.2, h0, roundIn_pole I_memH]; rfl
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact mem_cdisc.1 (bnk_pt h.sub s ht ▸ rnd_mem (hm ht))
  · rw [← bnk_pt h.sub s hx, ← bnk_pt h.sub s hy, e]

theorem rnd_real (x : ℝ) : ∃ c : ℂ, roundIn Complex.I (realPt x) = pt c ∧ ‖c‖ = 1 ∧ (0 < x → c.im < 0) ∧ (x < 0 → 0 < c.im) := by
  refine ⟨hd Complex.I x, roundIn_pt I_memH (by simp), ?_, ?_⟩
  · have e : hd Complex.I x = QuantumZipper.CA.cayley x := by
      unfold hd QuantumZipper.CA.cayley; simp
    rw [e]; exact InteractingSLE.WangWu.cayley_ofReal_norm x
  · have e : hd Complex.I x = QuantumZipper.CA.cayley x := by
      unfold hd QuantumZipper.CA.cayley; simp
    rw [e, InteractingSLE.WangWu.cayley_ofReal_im]
    have h1 : 0 < x ^ 2 + 1 := by positivity
    exact ⟨fun h => div_neg_of_neg_of_pos (by linarith) h1, fun h => div_pos (by linarith) h1⟩

/-- A real point of one bank only is near a disk; the index of the disk is one. -/
theorem wind_step (h : Is Z X) (h0 : X.start = pole) (h1 : X.finish = pt 0) {s : Side} {x : ℝ} (hx : realPt x ∈ (Z s).trace)
    (hn : realPt x ∉ (Z s.opp).trace) {c : ℂ} (hc : roundIn Complex.I (realPt x) = pt c) (hc1 : ‖c‖ = 1) : ∃ A : Set ℂ, IsPreconnected A ∧ A ⊆ ball 0 1 ∧
      Disjoint A (bnk Z s.opp '' Icc 0 1) ∧ c ∈ closure A ∧ c ∉ bnk Z s.opp '' Icc 0 1 ∧ ∃ z ∈ A, ‖z‖ < 1 ∧ (∀ r, z ∉ bnk Z r '' Icc 0 1) ∧
        windNum (crossLoop (bnk Z .right)) z - windNum (crossLoop (bnk Z .left)) z = 1 := by
  have hW := weak_of h.ord
  have hcr := bnk_crs h h0 h1
  have hcl : closure half ∈ [closure half] := by simp
  obtain ⟨t, ht, e⟩ := hx
  have hnc : (Z s).run t ∉ Z.contacts := fun h2 => hn (e ▸ N47_2Fin.contact_on _ h2)
  obtain ⟨C, hC, h2⟩ := hW.edge s t ht hnc
  have hxC : realPt x ∈ closure C.U := e ▸ frontier_subset_closure (across_open hC h2)
  have hoff : c ∉ bnk Z s.opp '' Icc 0 1 := by
    rintro ⟨r, hr, e2⟩
    refine hn ⟨r, hr, rnd_inj (h.sub (N47_2Fin.walk_closed _ (mem_image_of_mem _ hr))) (N47_2Fin.real_cl x) ?_⟩
    rw [← bnk_pt h.sub _ hr, e2, hc]
  obtain ⟨ε, hε, hb⟩ := exists_ball_disjoint (isCompact_image_Icc (hcr s.opp).cont).isClosed hoff
  have hsub : C.U ⊆ half := h.disk C hC
  -- a point of the disk near the real point
  have hcv : ContinuousWithinAt (fun y => value (roundIn Complex.I y)) C.U (realPt x) := by
    have h3 : ContinuousOn (fun y => value (roundIn Complex.I y)) (closure half) :=
      (val_cont (A := closure disc) pole_cdisc).comp (continuousOn_roundIn I_memH) fun y hy => rnd_mem hy
    exact (h3 _ (N47_2Fin.real_cl x)).mono (hsub.trans subset_closure)
  have hcx : value (roundIn Complex.I (realPt x)) = c := by rw [hc]; rfl
  obtain ⟨y, hyC, hy⟩ : ∃ y ∈ C.U, value (roundIn Complex.I y) ∈ ball c ε := by
    have h3 := hcv.tendsto.eventually (by rw [hcx]; exact ball_mem_nhds c hε)
    have : (𝓝[C.U] (realPt x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxC
    obtain ⟨y, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨y, h5, h4⟩
  set z := value (roundIn Complex.I y) with hz
  have hyh := hsub hyC
  have hzp : pt z = roundIn Complex.I y := pt_val (rnd_ne (subset_closure hyh))
  have hz1 : ‖z‖ < 1 := by
    obtain ⟨w, hw, e3⟩ := (bijOn_roundIn I_memH).mapsTo hyh
    rw [← hzp] at e3
    rw [← OnePoint.coe_injective e3]; exact mem_ball_zero_iff.1 hw
  have hyr : y ∉ Z.rim := disjoint_left.1 (disk_rim h.ord hC) hyC
  have hzr : ∀ r, z ∉ bnk Z r '' Icc 0 1 := fun r ⟨q, hq, e2⟩ => hyr (by
    have e3 : (Z r).run q = y := rnd_inj (h.sub (N47_2Fin.walk_closed _ (mem_image_of_mem _ hq))) (subset_closure hyh) (by rw [← bnk_pt h.sub _ hq, e2, hzp])
    rw [← e3]; exact N57_2Fin.rim_of (mem_image_of_mem _ hq))
  refine ⟨ball c ε ∩ ball 0 1, ((convex_ball c ε).inter (convex_ball 0 1)).isPreconnected, inter_subset_right, disjoint_left.2 fun w hw h3 => ?_, ?_, hoff,
    z, ⟨hy, mem_ball_zero_iff.2 hz1⟩, hz1, hzr, ?_⟩
  · have := hb w h3; have h4 := hw.1; rw [mem_ball, dist_eq_norm] at h4; linarith
  · have h3 : c ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hc1.le
    exact isOpen_ball.inter_closure ⟨mem_ball_self hε, h3⟩
  · obtain ⟨a, b, a1, b1, e3⟩ := (hcr .right).arg (hcr .left) hz1 (hzr _) (hzr _)
    have hocc : Z.occupied ⊆ half := iUnion₂_subset h.disk
    have key := band_index (F := roundIn Complex.I) (z := z) (a := fun r => r.select b a) hW ((continuousOn_roundIn I_memH).mono h.sub)
      (fun w hw => rnd_ne (h.sub hw)) (fun v hv => ?_) (fun h4 => N17_2Comp.pole_not_mem_half (hocc h4)) (rnd_inj.mono (hocc.trans subset_closure)) ?_ ?_
    · rw [ite_eq_left (by rw [hzp]; exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨C, hC, hyC⟩))] at key
      have h5 : a 1 - a 0 - (b 1 - b 0) = fullTurn := key
      rw [e3] at h5
      have h6 : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
      have h7 := mul_right_cancel₀ h6 (h5.trans (one_mul _).symm)
      exact_mod_cast h7
    · have h4 := (N47_2Fin.strip_roundIn I_memH).1.1.1.2.2.2.2 v (hocc hv) (rnd_ne (subset_closure (hocc hv)))
      exact h4
    · rintro ⟨w, hw, e4⟩
      rw [hzp] at e4
      exact hyr (rnd_inj (h.sub (Or.inr hw)) (subset_closure hyh) e4 ▸ hw)
    · intro r; cases r; exacts [b1, a1]

/-- **A positive real point of the left bank is on the right bank.** -/
theorem wall_pos (h : Is Z X) (h0 : X.start = pole) (h1 : X.finish = pt 0) {x : ℝ} (hx : 0 < x) (hL : realPt x ∈ (Z .left).trace) :
    realPt x ∈ (Z .right).trace := by
  by_contra hn
  obtain ⟨c, hc, hc1, hc2, -⟩ := rnd_real x
  obtain ⟨A, a1, a2, a3, a4, a5, z, hz, hz1, hzr, e⟩ := wind_step h h0 h1 hL hn hc hc1
  have h2 := (bnk_crs h h0 h1 .right).low a1 a2 a3 a4 hc1 (hc2 hx) a5 hz
  rcases (bnk_crs h h0 h1 .left).cases hz1 (hzr _) with h3 | h3 <;> rw [h2, h3] at e <;> norm_num at e

/-- **A negative real point of the right bank is on the left bank.** -/
theorem wall_neg (h : Is Z X) (h0 : X.start = pole) (h1 : X.finish = pt 0) {x : ℝ} (hx : x < 0) (hR : realPt x ∈ (Z .right).trace) :
    realPt x ∈ (Z .left).trace := by
  by_contra hn
  obtain ⟨c, hc, hc1, -, hc2⟩ := rnd_real x
  obtain ⟨A, a1, a2, a3, a4, a5, z, hz, hz1, hzr, e⟩ := wind_step h h0 h1 hR hn hc hc1
  have hl := bnk_crs h h0 h1 .left
  have h2 := windNum_crossLoop_eq_one_of_mem_closure hl.cont hl.zero hl.one hl.sub a1 a2 a3 a4 hc1 (hc2 hx) a5 hz
  rcases (bnk_crs h h0 h1 .right).cases hz1 (hzr _) with h3 | h3 <;> rw [h2, h3] at e <;> norm_num at e

end Band

end IGBlueprint.Lib.N68_1Fin
