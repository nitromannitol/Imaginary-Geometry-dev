import IGBlueprint.Lib.N11_1FinCyc

/-! # Node 11.1: lifts of the secant quotient on squares of paths -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function
open IGBlueprint.Lib.N11_1FinRail (IsArg isArg_arg isArg_exp int_const)

namespace IGBlueprint.Lib.N11_1FinCyc

/-- The closed square. -/
abbrev sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

theorem convex_sq : Convex ℝ sq := (convex_Icc 0 1).prod (convex_Icc 0 1)

/-- A lift of the argument on the square. -/
theorem lift_sq {K : ℝ × ℝ → ℂ} (hK : ContinuousOn K sq) (h0 : ∀ p ∈ sq, K p ≠ 0) {l : ℝ}
    (hl : IsArg l (K (0, 0))) :
    ∃ L : ℝ × ℝ → ℝ, ContinuousOn L sq ∧ (∀ p ∈ sq, IsArg (L p) (K p)) ∧ L (0, 0) = l := by
  set c : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hc
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hce : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by
    rw [hc]
    simp only
    rw [projIcc_of_mem _ ht]
  set B : ℝ × ℝ → ℂ := fun p => K (c p.1, c p.2) with hB
  have hBc : Continuous B := hK.comp_continuous
    ((hcc.comp continuous_fst).prodMk (hcc.comp continuous_snd)) fun p => ⟨hcm _, hcm _⟩
  have : SimplyConnectedSpace (univ : Set (ℝ × ℝ)) := by
    have : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
    infer_instance
  obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := (univ : Set (ℝ × ℝ))) this isOpen_univ hBc.continuousOn (by
      rintro ⟨p, -, h⟩
      exact h0 _ ⟨hcm _, hcm _⟩ h)
  have h1 : ∀ p ∈ sq, IsArg (L p).im (K p) := fun p hp => by
    have h2 := isArg_exp (L p)
    have h3 : Complex.exp (L p) = B p := he (mem_univ p)
    rw [h3, hB] at h2
    simp only at h2
    rwa [hce _ hp.1, hce _ hp.2] at h2
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ sq := by simp [sq]
  obtain ⟨n, hn⟩ := hl.int (h1 _ h00)
  refine ⟨fun p => (L p).im + n * (2 * Real.pi), ?_, fun p hp => ?_, by simp only; linarith⟩
  · exact ((Complex.continuous_im.comp_continuousOn (hL.mono (subset_univ _))).add
      continuousOn_const)
  · have h2 : IsArg ((n : ℝ) * (2 * Real.pi)) (1 : ℂ) := by
      refine ⟨one_ne_zero, ?_⟩
      rw [norm_one, Complex.ofReal_one, one_mul, eq_comm, Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    simpa using (h1 p hp).mul h2

/-- Two lifts on a preconnected set which agree at a point. -/
theorem lift_eq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {a b : X → ℝ}
    {w : X → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S) (ea : ∀ x ∈ S, IsArg (a x) (w x))
    (eb : ∀ x ∈ S, IsArg (b x) (w x)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    a x - b x = a y - b y :=
  int_const (u := fun x => a x - b x) hS (ha.sub hb) (fun z hz => (ea z hz).int (eb z hz)) hx hy

variable {O : Set ℂ} {N N' : ℂ → ℂ} {w : ℂ} {γ γ' : ℝ → ℂ} {x y x' y' : ℝ}

theorem rd_lt {N : ℂ → ℂ} {t : ℝ} (h : t < 1) : rd N γ x t = N (γ t) := by rw [rd, ite_eq_left h]

theorem rd_one {N : ℂ → ℂ} : rd N γ x 1 = x := by rw [rd, ite_eq_right (lt_irrefl _)]

/-- The quotient on the square. -/
def Kb (N N' : ℂ → ℂ) (γ γ' : ℝ → ℂ) (x y x' y' : ℝ) (p : ℝ × ℝ) : ℂ :=
  if p.1 < 1 ∧ p.2 < 1 then KO N N' (γ p.1, γ' p.2) else
    (rd N' γ y p.1 - rd N' γ' y' p.2) / (rd N γ x p.1 - rd N γ' x' p.2)

theorem Kb_symm (p : ℝ × ℝ) : Kb N N' γ γ' x y x' y' p = Kb N N' γ' γ x' y' x y p.swap := by
  unfold Kb
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h : p.1 < 1 ∧ p.2 < 1
  · rw [ite_eq_left h, ite_eq_left h.symm, KO_symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, ← neg_sub (rd N' γ' y' p.2),
      ← neg_sub (rd N γ' x' p.2), neg_div_neg_eq]

theorem Kb_quot {p : ℝ × ℝ} (h : ¬(p.1 < 1 ∧ p.2 < 1) ∨ γ p.1 ≠ γ' p.2) :
    Kb N N' γ γ' x y x' y' p =
      (rd N' γ y p.1 - rd N' γ' y' p.2) / (rd N γ x p.1 - rd N γ' x' p.2) := by
  by_cases h1 : p.1 < 1 ∧ p.2 < 1
  · rcases h with h | h
    · exact absurd h1 h
    · rw [Kb, ite_eq_left h1, KO, ite_eq_right h, rd_lt h1.1, rd_lt h1.2, rd_lt h1.1, rd_lt h1.2]
  · rw [Kb, ite_eq_right h1]

theorem Acc.rd_im (h : Duo O N N') (A : Acc O N N' w γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : t < 1) : 0 < (rd N γ x t).im ∧ 0 < (rd N' γ y t).im := by
  rw [rd_lt h1, rd_lt h1]
  exact ⟨h.u _ (A.mem t ⟨ht.1, h1⟩), h.u' _ (A.mem t ⟨ht.1, h1⟩)⟩

/-- At the outer sides of the square the readings are different. -/
theorem Acc.sep (h : Duo O N N') (A : Acc O N N' w γ x y) (A' : Acc O N N' w γ' x' y') {p : ℝ × ℝ}
    (hp : p ∈ sq) (h1 : ¬(p.1 < 1 ∧ p.2 < 1)) (h2 : p = (1, 1) → x ≠ x' ∧ y ≠ y') :
    rd N γ x p.1 ≠ rd N γ' x' p.2 ∧ rd N' γ y p.1 ≠ rd N' γ' y' p.2 := by
  obtain ⟨s, t⟩ := p
  have hs : s ∈ Icc (0 : ℝ) 1 := hp.1
  have ht : t ∈ Icc (0 : ℝ) 1 := hp.2
  simp only at h1 ⊢
  rcases lt_or_eq_of_le hs.2 with hs1 | rfl
  · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · exact absurd ⟨hs1, ht1⟩ h1
    · have h3 := A.rd_im h hs hs1
      rw [rd_one, rd_one]
      constructor
      · intro e
        have := h3.1
        rw [e, Complex.ofReal_im] at this
        exact lt_irrefl _ this
      · intro e
        have := h3.2
        rw [e, Complex.ofReal_im] at this
        exact lt_irrefl _ this
  · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · have h3 := A'.rd_im h ht ht1
      rw [rd_one, rd_one]
      constructor
      · intro e
        have := h3.1
        rw [← e, Complex.ofReal_im] at this
        exact lt_irrefl _ this
      · intro e
        have := h3.2
        rw [← e, Complex.ofReal_im] at this
        exact lt_irrefl _ this
    · obtain ⟨h3, h4⟩ := h2 rfl
      rw [rd_one, rd_one, rd_one, rd_one]
      exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem Kb_contAt (h : Duo O N N') (A : Acc O N N' w γ x y) (A' : Acc O N N' w γ' x' y') {p : ℝ × ℝ}
    (hp : p ∈ sq) (h2 : p = (1, 1) → x ≠ x' ∧ y ≠ y') :
    ContinuousWithinAt (Kb N N' γ γ' x y x' y') sq p := by
  have e1 := rd_cont h.op h.d A.cont A.mem A.lim
  have e2 := rd_cont h.op h.d' A.cont A.mem A.lim'
  have e3 := rd_cont h.op h.d A'.cont A'.mem A'.lim
  have e4 := rd_cont h.op h.d' A'.cont A'.mem A'.lim'
  have cf : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) →
      ContinuousWithinAt (fun q : ℝ × ℝ => f q.1) sq p := fun hf =>
    (hf p.1 hp.1).comp continuousWithinAt_fst fun q hq => hq.1
  have cs : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) →
      ContinuousWithinAt (fun q : ℝ × ℝ => f q.2) sq p := fun hf =>
    (hf p.2 hp.2).comp continuousWithinAt_snd fun q hq => hq.2
  by_cases h1 : p.1 < 1 ∧ p.2 < 1
  · have hU : {q : ℝ × ℝ | q.1 < 1 ∧ q.2 < 1} ∈ 𝓝 p :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds h1
    have h3 : ContinuousWithinAt (fun q : ℝ × ℝ => KO N N' (γ q.1, γ' q.2))
        (sq ∩ {q : ℝ × ℝ | q.1 < 1 ∧ q.2 < 1}) p := by
      refine ContinuousWithinAt.comp (x := p) (f := fun q : ℝ × ℝ => (γ q.1, γ' q.2))
        (g := KO N N') (t := O ×ˢ O) (h.KO_cont (γ p.1, γ' p.2) ⟨A.mem _ ⟨hp.1.1, h1.1⟩, A'.mem _ ⟨hp.2.1, h1.2⟩⟩) ?_
        fun q hq => ⟨A.mem _ ⟨hq.1.1.1, hq.2.1⟩, A'.mem _ ⟨hq.1.2.1, hq.2.2⟩⟩
      exact ((A.cont p.1 ⟨hp.1.1, h1.1⟩).comp continuousWithinAt_fst
        fun q hq => ⟨hq.1.1.1, hq.2.1⟩).prodMk ((A'.cont p.2 ⟨hp.2.1, h1.2⟩).comp
          continuousWithinAt_snd fun q hq => ⟨hq.1.2.1, hq.2.2⟩)
    have h4 : ContinuousWithinAt (Kb N N' γ γ' x y x' y') (sq ∩ {q : ℝ × ℝ | q.1 < 1 ∧ q.2 < 1}) p :=
      h3.congr (fun q hq => by
        have h5 : q.1 < 1 ∧ q.2 < 1 := hq.2
        rw [Kb, ite_eq_left h5]) (by rw [Kb, ite_eq_left h1])
    exact h4.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU))
  · have h3 := A.sep h A' hp h1 h2
    have h4 := ((cf e2).sub (cs e4)).div ((cf e1).sub (cs e3)) (sub_ne_zero.2 h3.1)
    have h5 : ∀ᶠ q in 𝓝[sq] p, rd N γ x q.1 - rd N γ' x' q.2 ≠ 0 :=
      ((cf e1).sub (cs e3)).eventually_ne (sub_ne_zero.2 h3.1)
    refine h4.congr_of_eventuallyEq ?_ (Kb_quot (Or.inl h1))
    filter_upwards [h5] with q hq
    refine Kb_quot ?_
    by_cases h6 : q.1 < 1 ∧ q.2 < 1
    · refine Or.inr fun e => hq ?_
      rw [rd_lt h6.1, rd_lt h6.2, e, sub_self]
    · exact Or.inl h6

theorem Kb_ne (h : Duo O N N') (A : Acc O N N' w γ x y) (A' : Acc O N N' w γ' x' y') {p : ℝ × ℝ}
    (hp : p ∈ sq) (h2 : p = (1, 1) → x ≠ x' ∧ y ≠ y') : Kb N N' γ γ' x y x' y' p ≠ 0 := by
  by_cases h1 : p.1 < 1 ∧ p.2 < 1
  · rw [Kb, ite_eq_left h1]
    exact h.KO_ne (A.mem _ ⟨hp.1.1, h1.1⟩) (A'.mem _ ⟨hp.2.1, h1.2⟩)
  · have h3 := A.sep h A' hp h1 h2
    rw [Kb, ite_eq_right h1]
    exact div_ne_zero (sub_ne_zero.2 h3.2) (sub_ne_zero.2 h3.1)

/-! ### The constant of an accessible point -/

/-- The difference of the principal arguments of the secants to the end. -/
def pr (N N' : ℂ → ℂ) (x y : ℝ) (z : ℂ) : ℝ := (N' z - y).arg - (N z - x).arg

/-- The constant which compares the lift along the path with the principal arguments. -/
def Cst (N N' : ℂ → ℂ) (w : ℂ) (γ : ℝ → ℂ) (x y c : ℝ) : Prop :=
  ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, IsArg (a s) (Kb N N' γ (fun _ => w) x y 0 0 (s, 0))) ∧
    a 0 = (deriv N' w / deriv N w).arg ∧ a 1 = pr N N' x y w + c

theorem isArg_div {z v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0) : IsArg (z.arg - v.arg) (z / v) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  refine (isArg_arg hz).mul ⟨inv_ne_zero hv, ?_⟩
  conv_lhs => rw [(isArg_arg hv).2]
  rw [mul_inv, ← Complex.exp_neg, norm_inv]
  push_cast
  rw [neg_mul]

theorem sub_real_ne {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z - x ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem isArg_pr (h : Duo O N N') {z : ℂ} (hz : z ∈ O) (x y : ℝ) :
    IsArg (pr N N' x y z) ((y - N' z) / (x - N z)) := by
  rw [← neg_sub (N' z), ← neg_sub (N z), neg_div_neg_eq]
  exact isArg_div (sub_real_ne (h.u' z hz) y) (sub_real_ne (h.u z hz) x)

theorem Kb_const (hw : γ' 0 = w) {s : ℝ} :
    Kb N N' γ γ' x y x' y' (s, 0) = Kb N N' γ (fun _ => w) x y 0 0 (s, 0) := by
  unfold Kb
  simp only
  rw [hw, rd_lt zero_lt_one, rd_lt zero_lt_one, rd_lt zero_lt_one, rd_lt zero_lt_one, hw]

theorem Kb_zero (hw : γ 0 = w) (hw' : γ' 0 = w) :
    Kb N N' γ γ' x y x' y' (0, 0) = deriv N' w / deriv N w := by
  rw [Kb, ite_eq_left ⟨zero_lt_one, zero_lt_one⟩, hw, hw', KO, ite_eq_left rfl]

theorem Acc.mem_w (A : Acc O N N' w γ x y) : w ∈ O := by
  rw [← A.base]
  exact A.mem 0 ⟨le_rfl, zero_lt_one⟩

theorem slice_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (s, (0 : ℝ)) ∈ sq := ⟨hs, by simp⟩

theorem exists_cst (h : Duo O N N') (A : Acc O N N' w γ x y) : ∃ c, Cst N N' w γ x y c := by
  have hw := A.mem_w
  have hk : ∀ {s : ℝ}, ((s, (0 : ℝ)) = ((1 : ℝ), (1 : ℝ)) → x ≠ x ∧ y ≠ y) := fun e => by
    simp at e
  obtain ⟨L, hL, hL1, hL0⟩ := lift_sq (K := fun p => Kb N N' γ γ x y x y (p.1, 0))
    (l := (deriv N' w / deriv N w).arg)
    (fun p hp => ContinuousWithinAt.comp (x := p) (f := fun q : ℝ × ℝ => (q.1, (0 : ℝ)))
      (g := Kb N N' γ γ x y x y) (t := sq) (Kb_contAt h A A (slice_one hp.1) hk)
      (continuousWithinAt_fst.prodMk continuousWithinAt_const) fun q hq => slice_one hq.1)
    (fun p hp => Kb_ne h A A (slice_one hp.1) hk) (by
      simp only
      rw [Kb_zero A.base A.base]
      exact isArg_arg (div_ne_zero (h.dne' hw) (h.dne hw)))
  refine ⟨L (1, 0) - pr N N' x y w, fun s => L (s, 0), ?_, fun s hs => ?_, hL0, by ring⟩
  · exact hL.comp (by fun_prop) fun s hs => slice_one hs
  · rw [← Kb_const A.base (x' := x) (y' := y)]
    exact hL1 _ (slice_one hs)

theorem pr_cont (h : Duo O N N') (A' : Acc O N N' w γ' x' y') (hx : x ≠ x') (hy : y ≠ y') :
    ContinuousOn (fun t => (rd N' γ' y' t - y).arg - (rd N γ' x' t - x).arg) (Icc 0 1) := by
  have key : ∀ {M : ℂ → ℂ} {a b : ℝ}, ContinuousOn (rd M γ' a) (Icc 0 1) → a ≠ b →
      (∀ t ∈ Icc (0 : ℝ) 1, t < 1 → 0 < (rd M γ' a t).im) →
      ContinuousOn (fun t => (rd M γ' a t - b).arg) (Icc 0 1) := by
    intro M a b hc hab him t ht
    have h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (rd M γ' a s - b).im := fun s hs => by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      rcases lt_or_eq_of_le hs.2 with h1 | rfl
      · exact (him s hs h1).le
      · rw [rd_one, Complex.ofReal_im]
    have h1 : rd M γ' a t - b ∈ Complex.slitPlane ∨
        ((rd M γ' a t - b).re < 0 ∧ (rd M γ' a t - b).im = 0) := by
      rcases lt_or_eq_of_le ht.2 with h1 | rfl
      · refine Or.inl (Complex.mem_slitPlane_iff.2 (Or.inr ?_))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact (him t ht h1).ne'
      · rw [rd_one, ← Complex.ofReal_sub, Complex.ofReal_re, Complex.ofReal_im]
        rcases lt_or_gt_of_ne hab with h2 | h2
        · exact Or.inr ⟨by linarith, rfl⟩
        · refine Or.inl (Complex.mem_slitPlane_iff.2 (Or.inl ?_))
          rw [Complex.ofReal_re]
          linarith
    have h2 : ContinuousWithinAt (fun s => rd M γ' a s - b) (Icc 0 1) t :=
      (hc t ht).sub continuousWithinAt_const
    rcases h1 with h1 | h1
    · exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (f := fun s => rd M γ' a s - (b : ℂ)) (Complex.continuousAt_arg h1) h2
    · exact ContinuousWithinAt.comp (g := Complex.arg) (f := fun s => rd M γ' a s - (b : ℂ))
        (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h1.1 h1.2) h2 h0
  exact (key (rd_cont h.op h.d' A'.cont A'.mem A'.lim') hy.symm fun t ht h1 =>
    (A'.rd_im h ht h1).2).sub (key (rd_cont h.op h.d A'.cont A'.mem A'.lim) hx.symm fun t ht h1 =>
      (A'.rd_im h ht h1).1)

theorem isArg_side (h : Duo O N N') (A' : Acc O N N' w γ' x' y') (hx : x ≠ x') (hy : y ≠ y') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsArg ((rd N' γ' y' t - y).arg - (rd N γ' x' t - x).arg) (Kb N N' γ γ' x y x' y' (1, t)) := by
  rw [Kb_quot (Or.inl fun e => lt_irrefl _ e.1)]
  simp only
  rw [rd_one, rd_one, ← neg_sub (rd N' γ' y' t), ← neg_sub (rd N γ' x' t), neg_div_neg_eq]
  rcases lt_or_eq_of_le ht.2 with h1 | rfl
  · exact isArg_div (sub_real_ne (A'.rd_im h ht h1).2 y) (sub_real_ne (A'.rd_im h ht h1).1 x)
  · rw [rd_one, rd_one]
    refine isArg_div (sub_ne_zero.2 ?_) (sub_ne_zero.2 ?_)
    · exact_mod_cast hy.symm
    · exact_mod_cast hx.symm

/-- **The lift at the corner.** -/
theorem corner (h : Duo O N N') (A' : Acc O N N' w γ' x' y') (hx : x ≠ x')
    (hy : y ≠ y') {c : ℝ} (hc : Cst N N' w γ x y c) {L : ℝ × ℝ → ℝ} (hL : ContinuousOn L sq)
    (hL1 : ∀ p ∈ sq, IsArg (L p) (Kb N N' γ γ' x y x' y' p))
    (hL0 : L (0, 0) = (deriv N' w / deriv N w).arg) :
    L (1, 1) = ((y' - y : ℝ) : ℂ).arg - ((x' - x : ℝ) : ℂ).arg + c := by
  obtain ⟨a, ha, ha1, ha0, hac⟩ := hc
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e1 := lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (a := fun s => L (s, 0)) (b := a)
    (hL.comp (by fun_prop) fun s hs => slice_one hs) ha
    (fun s hs => by
      have := hL1 _ (slice_one hs)
      rwa [Kb_const A'.base] at this) ha1 h11 h01
  simp only [hL0, ha0, sub_self, hac] at e1
  have e2 := lift_eq (S := Icc (0 : ℝ) 1) isPreconnected_Icc (a := fun t => L (1, t))
    (b := fun t => (rd N' γ' y' t - y).arg - (rd N γ' x' t - x).arg)
    (hL.comp (by fun_prop) fun s hs => ⟨h11, hs⟩) (pr_cont h A' hx hy)
    (fun s hs => hL1 _ ⟨h11, hs⟩) (fun s hs => isArg_side h A' hx hy hs) h11 h01
  simp only [rd_one, rd_lt zero_lt_one, A'.base] at e2
  rw [pr] at e1
  push_cast
  linarith

/-- **The constants of two accessible points.** -/
theorem cst_pair (h : Duo O N N') (A : Acc O N N' w γ x y) (A' : Acc O N N' w γ' x' y') (hx : x ≠ x')
    (hy : y ≠ y') {c c' : ℝ} (hc : Cst N N' w γ x y c) (hc' : Cst N N' w γ' x' y' c') :
    ((y' - y : ℝ) : ℂ).arg - ((x' - x : ℝ) : ℂ).arg + c =
      ((y - y' : ℝ) : ℂ).arg - ((x - x' : ℝ) : ℂ).arg + c' := by
  have hw := A.mem_w
  obtain ⟨L, hL, hL1, hL0⟩ := lift_sq (K := Kb N N' γ γ' x y x' y')
    (l := (deriv N' w / deriv N w).arg)
    (fun p hp => Kb_contAt h A A' hp fun _ => ⟨hx, hy⟩) (fun p hp => Kb_ne h A A' hp fun _ => ⟨hx, hy⟩)
    (by
      rw [Kb_zero A.base A'.base]
      exact isArg_arg (div_ne_zero (h.dne' hw) (h.dne hw)))
  have e1 := corner h A' hx hy hc hL hL1 hL0
  have hsw : ∀ p ∈ sq, p.swap ∈ sq := fun p hp => ⟨hp.2, hp.1⟩
  have e2 := corner h A hx.symm hy.symm hc' (L := fun p => L p.swap)
    (hL.comp continuous_swap.continuousOn hsw) (fun p hp => by
      rw [Kb_symm]
      exact hL1 _ (hsw p hp)) hL0
  rw [← e1, ← e2]
  rfl

theorem arg_real (t : ℝ) (_ht : t ≠ 0) : ((t : ℝ) : ℂ).arg = if t < 0 then Real.pi else 0 := by
  split_ifs with h
  · exact Complex.arg_ofReal_of_neg h
  · exact Complex.arg_ofReal_of_nonneg (not_lt.1 h)

/-- **Three accessible points are in the same cyclic order in both charts.** -/
theorem cyc (h : Duo O N N') {γ'' : ℝ → ℂ} {x'' y'' : ℝ} (A : Acc O N N' w γ x y)
    (A' : Acc O N N' w γ' x' y') (A'' : Acc O N N' w γ'' x'' y'') (hx : x ≠ x') (hx' : x' ≠ x'')
    (hx'' : x'' ≠ x) (hy : y ≠ y') (hy' : y' ≠ y'') (hy'' : y'' ≠ y) :
    (x < x' ∧ x' < x'' ∨ x' < x'' ∧ x'' < x ∨ x'' < x ∧ x < x') ↔
      (y < y' ∧ y' < y'' ∨ y' < y'' ∧ y'' < y ∨ y'' < y ∧ y < y') := by
  obtain ⟨c, hc⟩ := exists_cst h A
  obtain ⟨c', hc'⟩ := exists_cst h A'
  obtain ⟨c'', hc''⟩ := exists_cst h A''
  have e1 := cst_pair h A A' hx hy hc hc'
  have e2 := cst_pair h A' A'' hx' hy' hc' hc''
  have e3 := cst_pair h A'' A hx'' hy'' hc'' hc
  have hpi := Real.pi_pos
  rw [arg_real _ (sub_ne_zero.2 hy.symm), arg_real _ (sub_ne_zero.2 hx.symm),
    arg_real _ (sub_ne_zero.2 hy), arg_real _ (sub_ne_zero.2 hx)] at e1
  rw [arg_real _ (sub_ne_zero.2 hy'.symm), arg_real _ (sub_ne_zero.2 hx'.symm),
    arg_real _ (sub_ne_zero.2 hy'), arg_real _ (sub_ne_zero.2 hx')] at e2
  rw [arg_real _ (sub_ne_zero.2 hy''.symm), arg_real _ (sub_ne_zero.2 hx''.symm),
    arg_real _ (sub_ne_zero.2 hy''), arg_real _ (sub_ne_zero.2 hx'')] at e3
  simp only [sub_neg] at e1 e2 e3
  rcases lt_or_gt_of_ne hx with a1 | a1 <;> rcases lt_or_gt_of_ne hx' with a2 | a2 <;>
    rcases lt_or_gt_of_ne hx'' with a3 | a3 <;> rcases lt_or_gt_of_ne hy with b1 | b1 <;>
    rcases lt_or_gt_of_ne hy' with b2 | b2 <;> rcases lt_or_gt_of_ne hy'' with b3 | b3 <;>
    simp only [a1, a2, a3, b1, b2, b3, a1.le, a2.le, a3.le, b1.le, b2.le, b3.le, not_lt.2 a1.le,
      not_lt.2 a2.le, not_lt.2 a3.le, not_lt.2 b1.le, not_lt.2 b2.le, not_lt.2 b3.le, ite_true,
      ite_false, and_true, and_false, or_true, or_false, true_and, false_and, true_or, false_or,
      iff_true, true_iff, iff_false, false_iff, not_true_eq_false, not_false_eq_true] at e1 e2 e3 ⊢ <;>
    linarith

end IGBlueprint.Lib.N11_1FinCyc
