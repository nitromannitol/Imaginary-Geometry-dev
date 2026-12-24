namespace IGBlueprint.Root782
open IGBlueprint IGBlueprint.AnnularCut MeasureTheory Set Filter Topology Metric
open IGBlueprint.Lib
open IGBlueprint.Lib.N77_4 (uc)
open IGBlueprint.Lib.N78_2Host (line)
open IGBlueprint.Lib.N78_LastChamber
open scoped Real

theorem two_ordered (a b l r : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : (⟨[(a,l)],[(b,r)]⟩ : Word).ordered := by
  unfold Word.ordered
  refine ⟨fun i j _ => ?_, fun i => ?_, fun i j _ => ?_, fun j => ?_⟩
  · have e : i = j := by
      ext
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega
    exact le_of_eq (by rw [e])
  · have e : i = ⟨0, Nat.zero_lt_one⟩ := by
      ext
      have hi : i.val < 1 := i.isLt
      show i.val = 0
      omega
    rw [e]
    exact ha
  · have e : i = j := by
      ext
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega
    exact le_of_eq (by rw [e])
  · have e : j = ⟨0, Nat.zero_lt_one⟩ := by
      ext
      have hi : j.val < 1 := j.isLt
      show j.val = 0
      omega
    rw [e]
    exact hb

theorem two_cum (a b l r t : ℝ) (σ : Side) :
    (⟨[(a,l)],[(b,r)]⟩ : Word).cum σ t =
      match σ with
      | .left => if |a| ≤ t then l else 0
      | .right => if |b| ≤ t then r else 0 := by
  rw [N78_2Mark.cum_eq_sum]
  cases σ <;> simp [Word.atSide, Side.select]

theorem simple_between {c : Curve} (h : c.Simple) : c.between c.start c.finish = c := by
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have a : c.firstTime {c.start} = 0 := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨I0, rfl⟩))
      (IGBlueprint.Lib.N2_9.firstTime_nonneg _ _)
    rintro t (rfl | ht)
    exacts [zero_le_one, ht.1.1]
  have b : c.firstTime {c.finish} = 1 := by
    refine le_antisymm (IGBlueprint.Lib.N2_9.firstTime_le_one _ _) (le_csInf (insert_nonempty _ _) ?_)
    rintro t (rfl | ⟨ht, hv⟩)
    · exact le_rfl
    · exact (h ht I1 hv).ge
  unfold Curve.between
  rw [a, b, N1_1.part_zero_one]

theorem held_pair (I : AnnularCut) (A X : Curve) (s : Bool) (h : I.crossing (if s then (A, X) else (X, A))) :
    Held I.modulus (if s then I.driver else I.force) A := by
  have o : I.ordered (if s then (A, X) else (X, A)) := h.1
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace :=
    IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  cases s
  · obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 true
    exact ⟨q1, q2, q3, q4, q5, poles.2⟩
  · obtain ⟨q1, q2, q3, q4, q5, -⟩ := o.1 false
    exact ⟨q1, q2, q3, q4, q5, poles.1⟩

/-- A chamber re-marked at another point of the far edge is again a chamber. -/
theorem remark_disk (I : AnnularCut) (A : Curve) (s : Bool) (D : Chamber) (hD : D ∈ I.disks A s)
    (q : Sph) (hq : q ∈ closure D.U) (hqU : q ∉ D.U) (hqe : q ∈ I.oneEdge) (hq0 : q ≠ D.enter)
    (hp : pole ∉ closure D.U) : (⟨D.U, D.enter, q⟩ : Chamber) ∈ I.disks A s := by
  have comp : IsComp (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) D.U := hD.1
  have mk : D.marked := hD.2.1
  have gap : D.U ⊆ pt '' I.gap A s := hD.2.2.1
  have ent : D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := hD.2.2.2.1
  obtain ⟨f, ch⟩ := mk
  have new : ∃ g, StripChart g D.U D.enter q := by
    have img := N78_2Mark.chart_image ch
    rw [← img] at hq
    obtain ⟨z, hz, hfz⟩ := hq
    by_cases hzp : z = pole
    · have e : q = D.leave := by
        rw [← hfz, hzp]
        exact ch.1.2.2
      rw [e]
      exact ⟨f, ch⟩
    · have hzh : z ∉ half := fun h => hqU (hfz ▸ ch.1.1.1.2.2.1.1 h)
      rw [N78_2Host.closure_half_eq] at hz
      rcases hz with h | ⟨w, hw, rfl⟩
      · exact absurd h hzp
      have him : w.im = 0 := le_antisymm (le_of_not_gt fun h => hzh (N78_2Mark.mem_half'.2 h)) hw
      have ew : pt w = realPt w.re := by
        show pt w = pt (w.re : ℂ)
        congr 1
        exact Complex.ext rfl (by simp [him])
      rw [ew] at hfz
      have hx : w.re ≠ 0 := by
        intro h0
        apply hq0
        rw [← hfz, h0]
        exact ch.1.2.1
      have hU : pole ∉ D.U := fun h => hp (subset_closure h)
      refine ⟨f ∘ N78_2Mark.markH w.re hx, ?_⟩
      have := N78_2Mark.stripChart_remark ch hU w.re hx
      rwa [show f (pt (w.re : ℂ)) = q from hfz] at this
  exact ⟨comp, new, gap, ent, Or.inl hqe⟩

/-- The terminal word of a chamber whose far mark is on the outer edge. -/
theorem term_word (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (s : Bool) (A : Curve)
    (C : Chamber) (c : ℝ)
    (hmatch : ∀ a ∈ I.outer.receivers s, let x := a+fullTurn*I.outer.offsets s
      let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
      u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes → I.outer.height p x + (if s then p.d else 0) = c)
    (ch : StripChart C.chart C.U C.enter C.leave) (hpole : pole ∉ closure C.U)
    (sub : C.U ⊆ N78_2Host.band I.modulus) (yZ : ℝ) (hex : C.leave = pt ((I.modulus:ℂ) + yZ*Complex.I))
    (half_disk : ∃ r > 0, ∀ z ∈ ball ((I.modulus : ℂ) + yZ * Complex.I) r, z.re < I.modulus → pt z ∈ C.U)
    (hent : C.enter = pt (((if s then I.force else I.driver : ℝ):ℂ)*Complex.I))
    (hup : ∀ x t : ℝ, C.chart (realPt x) ∈ I.oneEdge → 1 ≤ t → C.chart (realPt (t*x)) ∈ I.oneEdge)
    (vready : (word p s I A C).ready)
    (hrec : ∃ O : Set Sph, IsOpen O ∧ I.receive s = O ∩ line I.modulus) :
    ∃ w : Word, terminalWord p s I A C w ∧ ∀ (σ : Side) (t : ℝ), 0 ≤ t →
      C.chart (realPt (σ.sign*t)) ∈ I.receive s → w.cum σ t = recSum p c σ := by
  classical
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hlam : lam p.q = π / Real.sqrt p.q := by
    unfold lam InteractingSLE.sleLambda
    rfl
  have hlam0 : 0 < lam p.q := by
    rw [hlam]
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have ent0 : C.enter ∉ line I.modulus := by
    rw [hent]
    rintro ⟨w, hw, h⟩
    have e := OnePoint.coe_injective h
    have hw' : w.re = I.modulus := hw
    rw [e] at hw'
    simp at hw'
    exact hM.ne hw'
  have ev : ∀ σ : Side, ∀ᶠ r in atTop, C.chart (realPt (σ.sign*r)) ∈ line I.modulus := fun σ =>
    N78_2Mark.eventually_far ch sub hex (by simp) half_disk σ
  have thr : ∀ σ : Side, ∃ T > 0, ∀ r, 0 ≤ r → (C.chart (realPt (σ.sign*r)) ∈ line I.modulus ↔ T ≤ r) :=
    fun σ => N78_2Mark.far_threshold ch hpole ent0 σ hup (ev σ)
  choose T hT0 hT using thr
  obtain ⟨cont, mono, per, er⟩ := edge_facts I hI
  have hbv : ∀ x x', x ≤ x' → (∀ a ∈ I.outer.boundary.changes, a ∉ Ioc x x') →
      I.outer.boundary.value x' = I.outer.boundary.value x := by
    intro x x' hxx h
    show (I.outer.jumps.map fun m => if m.1 ≤ x' then m.2 else 0).sum =
      (I.outer.jumps.map fun m => if m.1 ≤ x then m.2 else 0).sum
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have mem : m.1 ∈ I.outer.boundary.changes := List.mem_toFinset.2 (List.mem_map_of_mem hm)
    by_cases h1 : m.1 ≤ x
    · rw [if_pos h1, if_pos (h1.trans hxx)]
    · rw [if_neg h1, if_neg fun h2 => h _ mem ⟨not_le.1 h1, h2⟩]
  have hC0 : (0:ℝ) ∈ I.rightBank.changes := Finset.mem_insert_self _ _
  have hC : ∀ t ∈ Ico (0:ℝ) (2*π), I.edgeAngle t ∈ I.outer.boundary.changes → t ∈ I.rightBank.changes := by
    intro t ht hb
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨I.edgeAngle t, hb, ?_⟩)
    have h : ∃ y, y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = I.edgeAngle t := ⟨t, ht, rfl⟩
    exact mono.injective (Classical.epsilon_spec h).2
  have bank := N78_2Sits.bank_facts cont mono I.outer.boundary.changes I.outer.boundary.value hbv
    I.rightBank.changes hC0 hC
  set Ch : Set ℝ := {u | u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ I.rightBank.changes} with hCh
  have fin : ∀ R, (Ch ∩ Icc (-R) R).Finite := bank.1
  have step : ∀ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → ⌊y'/(2*π)⌋ = ⌊y/(2*π)⌋ ∧
      I.outer.boundary.value (I.edgeAngle (y' - 2*π*(⌊y'/(2*π)⌋ : ℤ))) =
        I.outer.boundary.value (I.edgeAngle (y - 2*π*(⌊y/(2*π)⌋ : ℤ))) := bank.2.1
  have ins : ∀ u ∉ Ch, u - 2*π*(⌊u/(2*π)⌋ : ℤ) ∈ Ioo 0 (2*π) := bank.2.2
  have rh : ∀ u ∉ Ch, I.rightHeight p u =
      I.outer.boundary.value (I.edgeAngle (u - 2*π*(⌊u/(2*π)⌋ : ℤ))) - (⌊u/(2*π)⌋ : ℤ)*p.r := by
    intro u hu
    have h : u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn := ins u hu
    show (if u - fullTurn*(⌊u/fullTurn⌋ : ℤ) ∈ Ioo 0 fullTurn then
      I.outer.boundary.value (I.edgeAngle (u - fullTurn*(⌊u/fullTurn⌋ : ℤ))) else 0) - _ = _
    rw [if_pos h]
    rfl
  set F : Side → ℝ → ℝ := fun σ u => σ.sign*(I.rightHeight p u + (if s then p.d else 0) -
      chi p.q*(if σ = .right then π/2 else -(3*π/2)))/lam p.q - 1 with hFdef
  have hF : ∀ σ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → F σ y' = F σ y := by
    intro σ y y' h
    have q := step y y' h
    have e : I.rightHeight p y' = I.rightHeight p y := by
      rw [rh y (h y left_mem_uIcc), rh y' (h y' right_mem_uIcc), q.2, q.1]
    simp only [hFdef, e]
  obtain ⟨w, wr, wnear, wfar⟩ := N78_2Mark.exists_farWord ch hpole Ch fin F hF T hT0 hT _ vready
  have hrecv : ∀ σ u, u ∉ Ch → pt ((I.modulus:ℂ) + u*Complex.I) ∈ I.receive s → F σ u = recSum p c σ := by
    intro σ u hu hm
    set n : ℤ := ⌊u/(2*π)⌋ with hn
    set v0 := u - 2*π*(n:ℤ) with hv0
    have v0m : v0 ∈ Ioo 0 (2*π) := ins u hu
    have ev0 := er v0 v0m
    have eu : I.edgeAngle u = I.edgeAngle v0 + (n:ℝ)*(2*π) := by
      rw [← per v0 n]
      congr 1
      rw [hv0]
      ring
    have val : (value (pt ((I.modulus : ℂ) + u * Complex.I))).im = u := by
      show ((I.modulus : ℂ) + u * Complex.I).im = u
      simp
    have ha : I.edgeAngle u - fullTurn*I.outer.offsets s ∈ I.outer.receivers s := by
      have q := hm.2
      rwa [val] at q
    have hx : I.edgeAngle u - fullTurn*I.outer.offsets s + fullTurn*I.outer.offsets s = I.edgeAngle u := by ring
    have fl : ⌊I.edgeAngle u/fullTurn⌋ = n := by
      rw [Int.floor_eq_iff]
      have h2 : (0:ℝ) < 2*π := by positivity
      show (n:ℝ) ≤ I.edgeAngle u/(2*π) ∧ I.edgeAngle u/(2*π) < n+1
      rw [le_div_iff₀ h2, div_lt_iff₀ h2, eu]
      constructor
      · linarith [ev0.1]
      · linarith [ev0.2]
    have red : I.edgeAngle u - fullTurn*(n:ℤ) = I.edgeAngle v0 := by
      show I.edgeAngle u - 2*π*(n:ℤ) = _
      rw [eu]
      ring
    have q := hmatch _ ha
    simp only [hx, fl] at q
    rw [red] at q
    have q2 := q ev0 (fun h => hu (hC v0 ⟨v0m.1.le, v0m.2⟩ h))
    have hh : I.outer.height p (I.edgeAngle u) = I.rightHeight p u := by
      rw [rh u hu]
      show I.outer.boundary.value (I.edgeAngle u - fullTurn*(⌊I.edgeAngle u/fullTurn⌋ : ℤ)) -
        (⌊I.edgeAngle u/fullTurn⌋ : ℤ)*p.r = _
      rw [fl, red]
    rw [hh] at q2
    have e2 : F σ u = σ.sign*(c - chi p.q*(if σ = .right then π/2 else -(3*π/2)))/lam p.q - 1 := by
      simp only [hFdef, q2]
    rw [e2]
    cases σ
    · simp only [recSum, Side.sign, reduceCtorEq, if_false]
      ring
    · simp only [recSum, Side.sign, if_true]
      ring
  have recval : ∀ (σ : Side) (t : ℝ), 0 ≤ t → C.chart (realPt (σ.sign*t)) ∈ I.receive s →
      w.cum σ t = recSum p c σ := fun σ t ht h =>
    N78_2Sits.far_value ch hrec ent0 Ch fin F (recSum p c) w hup wfar hrecv σ t ht h
  refine ⟨w, ⟨wr, fun σ r hr h => wnear σ r hr h, ?_⟩, recval⟩
  intro x hx y hxy hy
  have x0 : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [Word.breaks])
  have yCh : y ∉ Ch := hy
  rw [N78_2Mark.heights_eq_cum wr.1 p.q hx]
  have key : ∀ σ : Side, σ.sign*(σ.sign*x) = x → 0 ≤ σ.sign*x → w.cum σ (σ.sign*x) = F σ y := by
    intro σ e h0
    refine wfar σ (σ.sign*x) y h0 ?_ yCh
    rw [e]
    exact hxy
  rcases lt_or_gt_of_ne x0 with h | h
  · have k := key .left (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .left * x = -x := by simp [Side.sign]
    rw [e] at k
    rw [if_pos h, if_neg (not_lt.2 h.le), k, ← hlam]
    simp only [hFdef, Side.sign, reduceCtorEq, if_false]
    field_simp
    ring
  · have k := key .right (by simp [Side.sign]) (by simp [Side.sign]; exact h.le)
    have e : Side.sign .right * x = x := by simp [Side.sign]
    rw [e] at k
    rw [if_neg (not_lt.2 h.le), if_pos h, k, ← hlam]
    simp only [hFdef, Side.sign, if_true]
    field_simp
    ring

theorem ordered_no_pole (I : AnnularCut) (P : DirectedPair) (o : I.ordered P) :
    pole ∉ P.1.trace ∧ pole ∉ P.2.trace :=
  IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
    ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
    ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
    (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)

/-- The kernel on the landing event is the stopped chord of one terminal word in one chart. -/
theorem kernel_read (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) (s : Bool) (Z Y : Ribbon)
    (hpair : matchPair I (if s then Y else Z) (if s then Z else Y)) (htrim : Trim I s Z)
    (c : ℝ) (hc : c = π*chi p.q/2-lam p.q ∨ c = lam p.q-3*π*chi p.q/2)
    (hmatch : ∀ a ∈ I.outer.receivers s, let x := a+fullTurn*I.outer.offsets s
      let u := x-fullTurn*(⌊x/fullTurn⌋ : ℤ)
      u ∈ Ioo 0 fullTurn → u ∉ I.outer.boundary.changes → I.outer.height p x + (if s then p.d else 0) = c)
    (W : Word) (hWc : ∀ (e : Side) (r : ℝ), 0 ≤ r →
      (Z.chart (realPt (e.sign*r)) ∈ line 0 →
        W.cum e r = if s then (match e with | .left => p.left | .right => p.right) else 0) ∧
      (Z.chart (realPt (e.sign*r)) ∈ I.receive s → W.cum e r = recSum p c e))
    (G : Region) (f : SphereMap) (v : Word) (hside : Side773 I p.q s Z W G f v)
    (A : Curve) (J : Measure Curve) (hA : lands I Y (!s) A) (hk : I.crossingKernel p A s J) :
    ∃ G f v, Side773 I p.q s Z W G f v ∧
      Equivalent (J.restrict {X | lands I Z s X}) (Z.stopped (closure I.oneEdge) (I.receive s) f p.q v) := by
  classical
  obtain ⟨hZv, hZe, -, hWr, -, -, -, hland, hatTop, -⟩ := hside
  obtain ⟨ν, hν, -, ⟨D, hD, hDe, w0, hw0, hgiven⟩, -, hord, hpos, hJ⟩ := hk
  obtain ⟨X, hXE⟩ := nonempty_of_measure_ne_zero hpos.ne'
  have h : I.crossing (if s then (A, X) else (X, A)) := hXE.2
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨h0, hh0, sub, comp, far, entcl, only, rest⟩ := chamber_pocket I hI hs A X s h D hD hDe
  have hX := held_pair I A X s h
  obtain ⟨recD, Zsub, Zentry, Denter, entcl2, yZ, hyZ, Zexit⟩ :=
    moving_inside I p hI hm s Z Y hpair A hA hX D h0 hh0 comp far only
  have Dfacts := chamber_facts I hI hs A X s h D hD hDe
  have hpole : pole ∉ closure D.U := Dfacts.2.2.2
  have enter_start : D.enter = I.start s := Denter.trans Zentry
  have eq_entry : D.enter = pt (((if s then I.force else I.driver : ℝ):ℂ)*Complex.I) := enter_start
  have on_far : ∀ y : ℝ, pt ((I.modulus:ℂ) + y*Complex.I) ∈ I.oneEdge := fun y => ⟨_, by simp, rfl⟩
  have offU : ∀ q ∈ I.oneEdge, q ∉ D.U := by
    rintro q ⟨w, hw, rfl⟩ h
    obtain ⟨z, hz, e⟩ := sub h
    rw [OnePoint.coe_injective e] at hz
    have e1 : w.re = I.modulus := hw
    have e2 : w.re < I.modulus := (show w.re ∈ Ioo 0 I.modulus from hz).2
    linarith
  have on_base : ∀ y : ℝ, pt ((y:ℂ)*Complex.I) ∉ D.U := by
    intro y h
    obtain ⟨z, hz, e⟩ := sub h
    rw [OnePoint.coe_injective e] at hz
    have e2 : 0 < ((y:ℂ)*Complex.I).re := (show ((y:ℂ)*Complex.I).re ∈ Ioo 0 I.modulus from hz).1
    simp at e2
  have entry_ne : ∀ q ∈ I.oneEdge, q ≠ D.enter := by
    rintro q ⟨w, hw, rfl⟩ h
    rw [eq_entry] at h
    have e := OnePoint.coe_injective h
    have e1 : w.re = I.modulus := hw
    rw [e] at e1
    simp at e1
    exact hM.ne e1
  have exit_far : Z.exit ∈ I.oneEdge := Zexit ▸ on_far yZ
  have exit_cl : Z.exit ∈ closure D.U := by
    rw [Zexit]
    exact (far yZ hyZ).1
  obtain ⟨D', hD', eU, een, elv⟩ : ∃ D' : Chamber, D' ∈ I.disks A s ∧ D'.U = D.U ∧ D'.enter = D.enter ∧
      D'.leave = Z.exit :=
    ⟨_, remark_disk I A s D hD Z.exit exit_cl (offU _ exit_far) exit_far (entry_ne _ exit_far) hpole,
      rfl, rfl, rfl⟩
  have hD'e : (closure D'.U ∩ I.oneEdge).Nonempty := by
    rw [eU]
    exact hDe
  have D'facts := chamber_facts I hI hs A X s h D' hD' hD'e
  have ch' : StripChart D'.chart D'.U D'.enter D'.leave := Classical.epsilon_spec hD'.2.1
  have hpole' : pole ∉ closure D'.U := by
    rw [eU]
    exact hpole
  have sub' : D'.U ⊆ N78_2Host.band I.modulus := by
    rw [eU]
    exact sub
  have hl : -2 < p.left := by
    have hlam : 0 < lam p.q := by
      have h : lam p.q = π / Real.sqrt p.q := by
        unfold lam InteractingSLE.sleLambda
        rfl
      rw [h]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have h : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hlam
    show -2 < (p.r - p.d) / lam p.q - 2
    linarith
  have hr : -2 < p.right := by
    have hlam : 0 < lam p.q := by
      have h : lam p.q = π / Real.sqrt p.q := by
        unfold lam InteractingSLE.sleLambda
        rfl
      rw [h]
      exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have h : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    show -2 < p.d / lam p.q - 2
    linarith
  have marks : s = false → ∃ x : Side → ℝ,
      word p s I A D' = ⟨[(x .left,p.right)],[(x .right,p.left)]⟩ ∧
      ∀ σ : Side, x σ ≠ 0 ∧ 0 ≤ σ.sign*x σ ∧ D'.chart (realPt (x σ)) = pt ((I.nearestBase A σ : ℂ)*Complex.I) := by
    intro hsf
    have hen : D'.enter = I.start false := by rw [een, enter_start, hsf]
    have ex := D'facts.2.2.1 hsf hen
    choose x hx0 hx using ex
    have nd : ∀ σ : Side, I.nearestBase A σ ≠ I.driver := by
      intro σ
      have r := rest hsf
      cases σ
      · exact r.2.1.ne'
      · exact r.1.ne
    have x0 : ∀ σ : Side, x σ ≠ 0 := by
      intro σ h
      apply nd σ
      have q := hx σ
      rw [h] at q
      have e0 : D'.chart (realPt 0) = D'.enter := by
        show D'.chart (pt ((0:ℝ):ℂ)) = _
        rw [Complex.ofReal_zero]
        exact ch'.1.2.1
      rw [e0, hen] at q
      have := congrArg Complex.im (OnePoint.coe_injective q)
      simp at this
      exact this.symm
    refine ⟨x, ?_, fun σ => ⟨x0 σ, hx0 σ, hx σ⟩⟩
    have val : ∀ σ : Side,
        (value (InverseOn D'.chart (closure half) (pt ((I.nearestBase A σ:ℂ)*Complex.I)))).re = x σ := by
      intro σ
      have ex : ∃ z, z ∈ closure half ∧ D'.chart z = pt ((I.nearestBase A σ:ℂ)*Complex.I) :=
        ⟨_, N78_2Mark.realPt_mem_closure _, hx σ⟩
      have q := Classical.epsilon_spec ex
      have e : InverseOn D'.chart (closure half) (pt ((I.nearestBase A σ:ℂ)*Complex.I)) = realPt (x σ) :=
        ch'.2 q.1 (N78_2Mark.realPt_mem_closure _) (q.2.trans (hx σ).symm)
      rw [e]
      rfl
    unfold AnnularCut.word
    simp only [hsf, Bool.false_eq_true, if_false, if_pos hen, val]
  have same : s = true → word p s I A D' = ⟨[(0,p.left)],[(0,p.right)]⟩ := by
    intro hst
    unfold AnnularCut.word
    simp only [hst, if_true]
    rfl
  have vready : (word p s I A D').ready := by
    rcases Bool.eq_false_or_eq_true s with hst | hsf
    · rw [same hst]
      refine N78_2Mark.ready_of (two_ordered 0 0 _ _ le_rfl le_rfl) fun σ => ?_
      rw [two_cum]
      cases σ <;> simp [hl, hr]
    · obtain ⟨x, e, hx⟩ := marks hsf
      rw [e]
      have xl : x .left ≤ 0 := by
        have := (hx .left).2.1
        simp [Side.sign] at this
        exact this
      have xr : 0 ≤ x .right := by
        have := (hx .right).2.1
        simpa [Side.sign] using this
      refine N78_2Mark.ready_of (two_ordered _ _ _ _ xl xr) fun σ => ?_
      rw [two_cum]
      cases σ <;> simp [(hx .left).1, (hx .right).1]
  have hrec : ∃ O : Set Sph, IsOpen O ∧ I.receive s = O ∩ line I.modulus := by
    have e : I.receive s = N78_2Chamber1.angleSet I.modulus I.edgeAngle
        (fullTurn * I.outer.offsets s) (I.outer.receiverEnds s).1 (I.outer.receiverEnds s).2 := by
      ext z
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hz⟩
        have hw' : (I.modulus : ℂ) + w.im * Complex.I = w := by
          have h1 : w.re = I.modulus := hw
          rw [← h1]
          exact Complex.re_add_im w
        exact ⟨w.im, hz, by simp only [hw']⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨_, by simp, rfl⟩, ?_⟩
        have h1 : (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
          show ((I.modulus : ℂ) + y * Complex.I).im = y
          simp
        rw [h1]
        exact hy
    rw [e]
    exact N78_2Chamber1.angleSet_relOpen _ (edge_facts I hI).1 _ _ _
  obtain ⟨w', hw', recval⟩ := term_word I p hp hI s A D' c hmatch ch' hpole' sub' yZ (elv.trans Zexit)
    (by rw [eU]; exact (far yZ hyZ).2) (een.trans eq_entry) D'facts.2.1 vready hrec
  have B_ok : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → B.Simple ∧ B.start = I.start s := by
    intro B hB
    cases s
    · obtain ⟨q1, q2, -⟩ := hB.1 false
      exact ⟨q1, q2⟩
    · obtain ⟨q1, q2, -⟩ := hB.1 true
      exact ⟨q1, q2⟩
  have law : ν = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge) := by
    have e1 : ν = (inChart D.chart (chordal p.q w0)).map (fun B => B.through I.oneEdge) := by
      refine law_of_given_start ν _ D.enter ?_ hgiven
      filter_upwards [hord] with B hB
      exact ⟨(B_ok B hB).1, (B_ok B hB).2.trans enter_start.symm⟩
    rw [e1]
    exact word_law I p hp hI hs hm A X s h D D' hD hD' hDe hD'e w0 w' hw0 hw' eU.symm een.symm Dfacts D'facts
  have maps : MapsTo D'.chart (closure half) (closure D'.U) := fun z hz => by
    rw [← N78_2Mark.chart_image ch']
    exact mem_image_of_mem _ hz
  have law2 : ν = (inChart D'.chart (chordal p.q w')).map (fun B => B.through (closure I.oneEdge)) := by
    rw [law]
    refine Measure.map_congr ?_
    have ord : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
    have tr := N17_2Big.ae_trace_in ch'.1.1.2 isClosed_closure maps (N11_3Fin.ae_trace_half ord hw'.1)
    filter_upwards [tr] with B hB
    exact N78_2Mark.through_far fun h => hpole' (hB h)
  have ch'' : StripChart D'.chart D'.U Z.entry Z.exit := by
    have q := ch'
    rwa [een.trans Denter, elv] at q
  have hZr : ribbonFull Z (I.base ∪ I.oneEdge) := by
    obtain ⟨-, -, hBr, hCr, -⟩ := hpair
    cases s <;> assumption
  have hflank : Z.endFlanks ⊆ line 0 ∪ line I.modulus := fun q hq => (htrim hq).imp id fun h => h.1
  obtain ⟨sit, acc⟩ := N78_2Sits.sits_host Z hZv ch'' (by rw [eU]; exact Zsub) sub' hflank hZr.2.2
  have disj : Disjoint (closure I.oneEdge) D'.U := by
    have open_U : IsOpen D'.U := ch'.1.1.1.2.1.1
    have d : Disjoint I.oneEdge D'.U := disjoint_left.2 fun q hq h => offU q hq (eU ▸ h)
    exact d.closure_left open_U
  have front := N78_2Sits.receiver_frontier hrec sub' (by rw [eU]; exact recD)
  have hcrit : crit p.q < -2 := by
    unfold crit
    linarith [hp.1.2]
  have flank : ∀ (σ : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → Z.chart (realPt (σ.sign * r)) ∈ Z.endFlanks →
      Z.access D'.chart (realPt (σ.sign * r)) (realPt (σ.sign * t)) →
        crit p.q < W.cum σ r ∧ W.cum σ r = w'.cum σ t := by
    intro σ r t hr0 ht0 hfl hacc
    obtain ⟨ht, heq⟩ := acc _ (N78_2Mark.realPt_mem_closure _) _ hfl hacc
    rcases htrim hfl with hb | hrc
    swap
    · have a := (hWc σ r hr0).2 hrc
      have b := recval σ t ht0 (by rw [heq]; exact hrc)
      rw [a, b]
      refine ⟨?_, rfl⟩
      have q := N78_2Chamber1.matched_sums hp.1 hc
      cases σ
      · exact q.2
      · exact q.1
    have a := (hWc σ r hr0).1 hb
    have nf : D'.chart (realPt (σ.sign * t)) ∉ I.oneEdge := by
      rw [heq]
      intro h
      obtain ⟨z, hz, e⟩ := hb
      obtain ⟨z', hz', e'⟩ := h
      have e3 := OnePoint.coe_injective (e'.trans e.symm)
      have e1 : z'.re = I.modulus := hz'
      have e2 : z.re = 0 := hz
      rw [e3, e2] at e1
      exact hM.ne e1
    have b := hw'.2.1 σ t ht0 nf
    rw [a, b]
    rcases Bool.eq_false_or_eq_true s with hst | hsf
    · rw [same hst, two_cum]
      cases σ
      · simp only [hst, if_true, abs_zero, if_pos ht0, and_true]
        linarith
      · simp only [hst, if_true, abs_zero, if_pos ht0, and_true]
        linarith
    have zero : (word p s I A D').cum σ t = 0 := by
      obtain ⟨x, evw, hx⟩ := marks hsf
      rw [evw, two_cum]
      suffices hlt : t < |x σ| by
        cases σ <;> simp [not_le.2 hlt]
      obtain ⟨w, hw, ew⟩ := hb
      obtain ⟨y, eiy⟩ : ∃ y : ℝ, Z.chart (realPt (σ.sign * r)) = pt ((y:ℂ)*Complex.I) := by
        refine ⟨w.im, ?_⟩
        rw [← ew]
        have e2 : w.re = 0 := hw
        congr 1
        exact Complex.ext (by simp [e2]) (by simp)
      have en : D'.enter = pt ((I.driver:ℂ)*Complex.I) := by
        rw [een, enter_start, hsf]
        rfl
      have e0 : D'.chart (pt 0) = D'.enter := ch'.1.2.1
      by_cases hy0 : y = I.driver
      · have e1 : realPt (σ.sign * t) = pt 0 :=
          ch'.2 ht N78_2Host.pt_zero_mem_closure_half (by rw [heq, eiy, hy0, e0, en])
        have e2 : ((σ.sign * t : ℝ) : ℂ) = 0 := OnePoint.coe_injective e1
        have e3 : σ.sign * t = 0 := by exact_mod_cast e2
        have t0 : t = 0 := by
          cases σ <;> simp [Side.sign] at e3 <;> exact e3
        rw [t0]
        exact abs_pos.2 (hx σ).1
      have r' := rest hsf
      have dcl : pt ((I.driver:ℂ)*Complex.I) ∈ closure D.U := by
        have q := entcl2
        rw [Zentry, hsf] at q
        exact q
      have seg := r'.2.2.2.2.1 dcl
      have iycl : pt ((y:ℂ)*Complex.I) ∈ closure D.U := by
        rw [← eiy, ← heq, ← eU]
        exact maps ht
      have yint : y ∈ Ioo (I.nearestBase A .right) (I.nearestBase A .left) :=
        r'.2.2.2.2.2 y iycl (base_off I hI s Z Y hpair hX hA y (eiy ▸ hfl))
      have dint : I.driver ∈ Icc (I.nearestBase A .right) (I.nearestBase A .left) := ⟨r'.1.le, r'.2.1.le⟩
      have common : ∀ σ' : Side,
          I.nearestBase A σ' ∈ Icc (I.nearestBase A .right) (I.nearestBase A .left) →
          I.nearestBase A σ' ≠ I.driver → y ≠ I.nearestBase A σ' →
          (∃ τ ∈ Icc (0:ℝ) 1, y = I.driver + τ*(I.nearestBase A σ' - I.driver)) → t < |x σ'| ∧ σ = σ' := by
        intro σ' nin nne yne ⟨τ, hτ, yτ⟩
        set n := I.nearestBase A σ' with hn
        set φ : ℝ → Sph := fun τ => pt (((I.driver + τ*(n - I.driver) : ℝ):ℂ)*Complex.I) with hφ
        have φc : ContinuousOn φ (Icc 0 1) := (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
        have φi : InjOn φ (Icc 0 1) := by
          intro a _ b _ h
          have q := congrArg Complex.im (OnePoint.coe_injective h)
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
            mul_one, mul_zero, add_zero] at q
          exact mul_right_cancel₀ (sub_ne_zero.2 nne) (add_left_cancel q)
        have h0' : φ 0 = D'.enter := by
          rw [en]
          show pt (((I.driver + 0*(n - I.driver) : ℝ):ℂ)*Complex.I) = _
          rw [zero_mul, add_zero]
        have h1' : φ 1 = D'.chart (realPt (x σ')) := by
          rw [(hx σ').2.2]
          show pt (((I.driver + 1*(n - I.driver) : ℝ):ℂ)*Complex.I) = _
          rw [one_mul, add_sub_cancel]
        have mem : ∀ τ ∈ Icc (0:ℝ) 1, φ τ ∈ closure D'.U ∧ φ τ ∉ D'.U := by
          intro τ hτ
          rw [eU]
          exact ⟨seg _ ((convex_Icc _ _).add_smul_sub_mem dint nin hτ), on_base _⟩
        have hb' : ∀ τ ∈ Icc (0:ℝ) 1, φ τ ≠ D'.leave := by
          intro τ _ h
          rw [elv, Zexit] at h
          have q := congrArg Complex.re (OnePoint.coe_injective h)
          simp at q
          exact hM.ne q
        have inimg : D'.chart (realPt (σ.sign * t)) ∈ φ '' Icc 0 1 := by
          refine ⟨τ, hτ, ?_⟩
          rw [heq, eiy, yτ]
        obtain ⟨τ', hτ', eτ⟩ := N78_2Mark.preimage_arc ch' φ φc φi h0' h1' mem hb' ht inimg
        have e1' : ((σ.sign * t : ℝ) : ℂ) = (τ' : ℂ) := OnePoint.coe_injective eτ
        have e1 : σ.sign * t = τ' := Complex.ofReal_injective e1'
        rw [← e1] at hτ'
        have tpos : 0 < t := by
          refine lt_of_le_of_ne ht0 fun h => hy0 ?_
          have q : D'.chart (realPt (σ.sign * t)) = D'.enter := by
            rw [← h, mul_zero]
            show D'.chart (pt ((0:ℝ):ℂ)) = _
            rw [Complex.ofReal_zero]
            exact e0
          rw [heq, eiy, en] at q
          have := congrArg Complex.im (OnePoint.coe_injective q)
          simpa using this
        have sx := (hx σ').2.1
        have hs2 : σ'.sign * x σ' = |x σ'| := by
          cases σ'
          · simp only [Side.sign] at sx ⊢
            rw [abs_of_nonpos (by linarith)]
            ring
          · simp only [Side.sign] at sx ⊢
            rw [abs_of_nonneg (by linarith), one_mul]
        have key : σ = σ' ∧ t ≤ |x σ'| := by
          rw [← hs2]
          rcases mem_uIcc.1 hτ' with ⟨a, b⟩ | ⟨a, b⟩ <;> cases σ <;> cases σ' <;>
            simp only [Side.sign] at a b sx ⊢ <;>
            first
              | exact ⟨rfl, by linarith⟩
              | exact ⟨trivial, by linarith⟩
              | linarith
              | (exfalso; linarith)
        refine ⟨lt_of_le_of_ne key.2 fun h => yne ?_, key.1⟩
        have e2 : σ.sign * t = x σ' := by
          rw [key.1, h, ← hs2]
          cases σ' <;> simp [Side.sign]
        have q := heq
        rw [e2, (hx σ').2.2, eiy] at q
        have := congrArg Complex.im (OnePoint.coe_injective q)
        simp at this
        exact this.symm
      have uv : I.nearestBase A .right ≤ I.nearestBase A .left := r'.1.le.trans r'.2.1.le
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · have nne : I.nearestBase A .right - I.driver < 0 := by linarith [r'.1]
        obtain ⟨k1, k2⟩ := common .right ⟨le_rfl, uv⟩ r'.1.ne yint.1.ne'
          ⟨(y - I.driver)/(I.nearestBase A .right - I.driver),
            ⟨div_nonneg_of_nonpos (by linarith) nne.le,
              (div_le_one_of_neg nne).2 (by linarith [yint.1])⟩,
            by rw [div_mul_cancel₀ _ nne.ne]; ring⟩
        rw [k2]
        exact k1
      · have nne : 0 < I.nearestBase A .left - I.driver := by linarith [r'.2.1]
        obtain ⟨k1, k2⟩ := common .left ⟨uv, le_rfl⟩ r'.2.1.ne' yint.2.ne
          ⟨(y - I.driver)/(I.nearestBase A .left - I.driver),
            ⟨div_nonneg (by linarith) nne.le, (div_le_one nne).2 (by linarith [yint.2])⟩,
            by rw [div_mul_cancel₀ _ nne.ne']; ring⟩
        rw [k2]
        exact k1
    rw [zero]
    simp only [hsf, Bool.false_eq_true, if_false, and_true]
    linarith
  refine ⟨D'.U, D'.chart, w', ⟨hZv, hZe, sit, hWr, hw'.1, disj, front, hland, hatTop, flank⟩, ?_⟩
  have stop : Z.stopped (closure I.oneEdge) (I.receive s) D'.chart p.q w' = ν.restrict
      {B | B.start = Z.entry ∧ B.openTrace ⊆ Z.inner ∪ Z.endFlanks ∧
        trueLanding (closure I.oneEdge) (I.receive s) B} := by
    rw [law2]
    rfl
  rw [stop, hJ]
  have sets : ({B | lands I Z s B} : Set Curve) =ᵐ[ν]
      ({B | B.start = Z.entry ∧ B.openTrace ⊆ Z.inner ∪ Z.endFlanks ∧
        trueLanding (closure I.oneEdge) (I.receive s) B} : Set Curve) := by
    filter_upwards [hord] with B hB
    have hp' : pole ∉ B.trace := by
      have q := ordered_no_pole I _ hB
      cases s
      · exact q.1
      · exact q.2
    have e : B.firstTime (closure I.oneEdge) = B.firstTime I.oneEdge := by
      have e' : {t ∈ unitInterval | B.run t ∈ closure I.oneEdge} = {t ∈ unitInterval | B.run t ∈ I.oneEdge} := by
        ext t
        constructor
        · rintro ⟨ht, h⟩
          rcases N78_2Host.closure_line_subset I.modulus h with h1 | h1
          · exact absurd ⟨t, ht, h1⟩ hp'
          · exact ⟨ht, h1⟩
        · rintro ⟨ht, h⟩
          exact ⟨ht, subset_closure h⟩
      unfold Curve.firstTime
      rw [e']
    show lands I Z s B = _
    apply propext
    constructor
    · rintro ⟨a, b, c1, c2, c3⟩
      exact ⟨a, b, c1, c2.trans subset_closure, e.trans c3⟩
    · rintro ⟨a, b, c1, -, c3⟩
      exact ⟨a, b, c1, fun z hz => hz.1, e.symm.trans c3⟩
  rw [← Measure.restrict_congr_set sets]
  refine N78_2Mark.equivalent_normalize ν _ _ hpos ?_
  filter_upwards [hord] with B hB hL
  obtain ⟨hst, hop, hfin, -, hft⟩ := hL
  have hsim := (B_ok B hB).1
  have cross : I.crossing (if s then (A, B) else (B, A)) := by
    refine ⟨hB, ?_⟩
    have a := hA.2.2.1
    cases s
    · exact ⟨hfin, a⟩
    · exact ⟨a, hfin⟩
  have far_B : B.finish ∈ I.oneEdge := hfin.1
  have hDB := remark_disk I A s D hD B.finish (recD hfin) (offU _ far_B) far_B (entry_ne _ far_B) hpole
  refine ⟨⟨_, hDB, ?_⟩, cross⟩
  have piece : (⟨D.U, D.enter, B.finish⟩ : Chamber).piece B = B := by
    show B.between D.enter B.finish = B
    rw [enter_start, ← (B_ok B hB).2]
    exact simple_between hsim
  have near : ∃ u ∈ Ioo (0:ℝ) 1, (B.part u 1).openTrace ⊆ D.U := by
    have nb : B.finish ∉ closure I.base := by
      intro h
      obtain ⟨w, hw, ew⟩ := far_B
      rcases N78_2Host.closure_line_subset 0 h with h1 | ⟨z, hz, ez⟩
      · rw [← ew] at h1
        exact OnePoint.coe_ne_infty _ h1
      · have e3 := OnePoint.coe_injective (ez.trans ew.symm)
        have e1 : w.re = I.modulus := hw
        have e2 : z.re = 0 := hz
        rw [← e3, e2] at e1
        exact hM.ne e1
    have cw : Tendsto B.run (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 B.finish) :=
      (N1_2.continuousOn_run B 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have evb : ∀ᶠ t in 𝓝[Ioo (0:ℝ) 1] 1, B.run t ∉ closure I.base :=
      cw.eventually (isClosed_closure.isOpen_compl.mem_nhds nb)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at evb
    obtain ⟨δ, δ0, hδ⟩ := evb
    have u0 : (0:ℝ) < max (1 - δ/2) (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have u1 : max (1 - δ/2) (1/2) < (1:ℝ) := max_lt (by linarith) (by norm_num)
    refine ⟨_, ⟨u0, u1⟩, ?_⟩
    rw [N15_1.openTrace_part' hsim u0.le u1 le_rfl]
    rintro _ ⟨t, ht, rfl⟩
    have t01 : t ∈ Ioo (0:ℝ) 1 := ⟨u0.trans ht.1, ht.2⟩
    have tδ : dist t 1 < δ := by
      have q : 1 - δ/2 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2]
    have nbt := hδ tδ t01
    have nfar : B.run t ∉ I.oneEdge := by
      intro h
      have q : B.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, by rintro a (rfl | ha); exacts [zero_le_one, ha.1.1]⟩
          (mem_insert_of_mem _ ⟨⟨t01.1.le, t01.2.le⟩, h⟩)
      rw [hft] at q
      exact absurd q (not_le.2 t01.2)
    rcases hop ⟨t, t01, rfl⟩ with h | h
    · exact Zsub (hZv.2.1 h)
    · rcases htrim h with h1 | h1
      · exact absurd (subset_closure h1) nbt
      · exact absurd h1.1 nfar
  unfold AnnularCut.firstMatch
  simp only [piece]
  exact ⟨hfin, ⟨hfin, fun z hz => hz.1, hft⟩, near⟩

/-- `chamber_data` of the root, from `chamber_facts` and `word_law`. -/
theorem chamber_data_proof (I : AnnularCut) (p : PairParameters) (hp : p.good) (hI : I.marked) (hs : I.separated)
    (hm : I.outer.matched p) : ∃ W : Bool → Ribbon → Word, ∀ B C, matchPair I B C →
      (∀ s : Bool, let Z := if s then C else B
        Trim I s Z → IsFiniteMeasure (refLaw I p.q s Z (W s Z)) ∧ ∃ G f v, Side773 I p.q s Z (W s Z) G f v) ∧
      (Trim I true C → ∀ A J, lands I B false A → I.crossingKernel p A true J →
        ∃ G f v, Side773 I p.q true C (W true C) G f v ∧
          Equivalent (J.restrict {X | lands I C true X}) (C.stopped (closure I.oneEdge) (I.receive true) f p.q v)) ∧
      (Trim I false B → ∀ A J, lands I C true A → I.crossingKernel p A false J →
        ∃ G f v, Side773 I p.q false B (W false B) G f v ∧
          Equivalent (J.restrict {X | lands I B false X}) (B.stopped (closure I.oneEdge) (I.receive false) f p.q v)) := by
  obtain ⟨c, W, hc, h⟩ := chamber_first_words I p hp hI hs hm
  refine ⟨W, fun B C hBC => ⟨fun s => ?_, fun htrim A J hA hk => ?_, fun htrim A J hA hk => ?_⟩⟩
  · intro Z htrim
    exact (h B C hBC s htrim).2
  · obtain ⟨sums, -, G, f, v, hside⟩ := h B C hBC true htrim
    exact kernel_read I p hp hI hs hm true C B hBC htrim (c true) (hc true).1 (hc true).2 (W true C) sums
      G f v hside A J hA hk
  · obtain ⟨sums, -, G, f, v, hside⟩ := h B C hBC false htrim
    exact kernel_read I p hp hI hs hm false B C hBC htrim (c false) (hc false).1 (hc false).2 (W false B) sums
      G f v hside A J hA hk

#print axioms IGBlueprint.Root782.chamber_data_proof

/-- `sub_ribbons` of the root. -/
theorem sub_ribbons_proof (I : AnnularCut) (hI : I.marked) (hs : I.separated) (Z : Ribbon) (s : Bool) (hZ : Z.valid)
    (hR : ribbonFull Z (I.base ∪ I.oneEdge)) (hm : trueLanding I.oneEdge (I.receive s) Z.model)
    (hsub : Z.outer ⊆ I.strip) : ∃ N : ℕ → Ribbon, Exhausts I s Z N := by
  obtain ⟨N, hN, hends, hsec, hexh⟩ := IGBlueprint.Lib.N78_2Trim.exists_trim I s (I.receive_relOpen hI s) Z hZ
    hR.1.1 hR.2.1.2.1 hm hsub
  refine ⟨N, fun n => ?_, ?_⟩
  · obtain ⟨hv, hio, hinner, houter, hchart, hentry, hexit, hmodel, hfl, htrim⟩ := hN n
    refine ⟨hv, ⟨?_, ?_, ?_⟩, houter.le, hmodel, htrim⟩
    · obtain ⟨hopen, hev, hchord⟩ := hR.1
      refine ⟨hio, ?_, ?_⟩
      · rw [hchart]
        exact hends n hev
      · rw [hchart, hmodel]
        exact hchord
    · obtain ⟨-, hflR, ε, hε, h0, h1⟩ := hR.2.1
      obtain ⟨δ, hδ, h0', h1'⟩ := hsec n _ ε hε h0 h1
      refine ⟨hio, hfl.trans hflR, δ, hδ, ?_, ?_⟩
      · rw [hentry, hmodel]
        exact h0'
      · rw [hexit, hmodel]
        exact h1'
    · intro u hu h
      rw [hchart] at h ⊢
      rw [houter]
      exact hR.2.2 u hu (hfl h)
  · ext A
    rw [mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn⟩ := hexh A h1 h2 h3
      obtain ⟨-, -, -, -, -, hentry, -⟩ := hN n
      exact ⟨n, h1.trans hentry.symm, hn, h3⟩
    · rintro ⟨n, h1, h2, h3⟩
      obtain ⟨-, -, hinner, -, -, hentry, -, -, hfl, -⟩ := hN n
      exact ⟨h1.trans hentry, h2.trans (union_subset_union hinner hfl), h3⟩

/-! Both statements are the root's, and the sorried declarations under them. -/
example : type_of% @IGBlueprint.Root782.chamber_data := @IGBlueprint.Root782.chamber_data_proof
example : type_of% @IGBlueprint.Root782.sub_ribbons := @IGBlueprint.Root782.sub_ribbons_proof

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for root in [``IGBlueprint.Root782.chamber_data_proof, ``IGBlueprint.Root782.sub_ribbons_proof] do
    let mut seen : NameSet := {}
    let mut stack : List Name := [root]
    let mut found : Array Name := #[]
    repeat
      match stack with
      | [] => break
      | n :: rest =>
        stack := rest
        if !seen.contains n then
          seen := seen.insert n
          if let some ci := env.find? n then
            let cs := ci.type.getUsedConstants ++
              ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
            if cs.contains ``sorryAx then found := found.push n
            stack := cs.toList ++ stack
    logInfo m!"SORRIED under {root}: {found}"

end IGBlueprint.Root782
