import IGBlueprint.Lib.N77_5FinPrdSgo
import IGBlueprint.Lib.N77_5FinFstLenStb

/-!
# 77.5, geometry given the first path: the stubs on the lifts of two first paths

`stubs_shift`: two first paths which keep the same stubs with the same integer `j` have lifts which agree on both stubs up to ONE deck
shift `n` and a change of time. On both stubs the shift is the same because the number of turns between the tips is `j` for both.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd.Fgo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5FinFst.Len

local notation "I" => unitInterval

/-- The clock does not see a deck shift. -/
theorem ex_shift (b : Passage) (n : ℤ) (t : ℝ) : ex (b.translate n) t = ex b t := by
  rcases le_or_gt t 0 with h | h
  · simp [ex, lineArc, h]
  rcases le_or_gt 1 t with h' | h'
  · simp [ex, lineArc, h', not_le.2 h]
  · rw [ex_mid ⟨h, h'⟩, ex_mid ⟨h, h'⟩]
    exact congrArg pt (N77_5Tips.exp_deck n _)

theorem line_shift {b : Passage} (hb : b.line) (n : ℤ) : (b.translate n).line := N77_5Second.line_translate hb n

theorem lift_shift {b : Passage} {X : Curve} (h : b.lifts X) (n : ℤ) : (b.translate n).lifts X := by
  refine ⟨line_shift h.1 n, ?_⟩
  rw [← h.2, N77_2Fin.exp_fun (N77_2Fin.proper_of_line h.1).1, N77_2Fin.exp_fun (N77_2Fin.proper_of_line (line_shift h.1 n)).1]
  exact congrArg Curve.ofFun (funext fun t => ex_shift b n t)

theorem mono_ψ {X : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (hc : Clk X b φ ψ) : StrictMonoOn ψ I := by
  intro s hs t ht hst
  by_contra! hn
  have := hc.mono.monotoneOn (hc.mψ ht) (hc.mψ hs) hn
  rw [hc.φψ s hs, hc.φψ t ht] at this
  exact absurd hst (not_lt.2 this)

/-- **The time of a tip which is visited once**, and the stub on the clock of the lift. -/
theorem tip_time {X W : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (hc : Clk X b φ ψ) {p q : ℝ} (hp : p = 0 ∨ p = 1) (hq : q ∈ I)
    (h : X.part p q = W) {z : ℂ} (hz : z ≠ 0) (hW : W.finish = pt z) (hv : X.visits (pt z) = 1) :
    ψ q ∈ Ioo (0 : ℝ) 1 ∧ ex b (ψ q) = pt z ∧ (∀ r ∈ I, ex b r = pt z → r = ψ q) ∧ ex b '' uIcc p (ψ q) = W.trace ∧
      X.firstTime {pt z} = φ (ψ q) := by
  have e0 : X.run q = pt z := by rw [← hW, ← h, N1_1J.part_finish]
  have e1 : ex b (ψ q) = pt z := by rw [← hc.run _ (hc.mψ hq), hc.φψ q hq, e0]
  have hpI : p ∈ I := by rcases hp with rfl | rfl; exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have fix : φ p = p ∧ ψ p = p := by
    rcases hp with rfl | rfl
    · exact ⟨hc.zero, by have := hc.ψφ 0 hpI; rwa [hc.zero] at this⟩
    · exact ⟨hc.one, by have := hc.ψφ 1 hpI; rwa [hc.one] at this⟩
  refine ⟨(inner (hc.mψ hq) hz e1).1, e1, fun r hr hh => ?_, ?_, by rw [hc.φψ q hq]; exact one_time hv hq e0⟩
  · rw [← hc.run r hr] at hh
    have h1 := one_time hv (hc.mφ hr) hh
    rw [one_time hv hq e0] at h1
    rw [h1, hc.ψφ r hr]
  · have hF : Continuous fun s => X.run (p + (q - p) * s) := (N17_2Window.continuous_run X).comp (by fun_prop)
    have e2 : W.trace = X.run '' uIcc p q := by
      rw [← h]
      show (Curve.ofFun fun s => X.run (p + (q - p) * s)).trace = _
      rw [N5_2.trace_ofFun hF.continuousOn]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨_, ?_, rfl⟩
        rcases le_total p q with hl | hl
        · rw [uIcc_of_le hl]; constructor <;> nlinarith [hx.1, hx.2]
        · rw [uIcc_of_ge hl]; constructor <;> nlinarith [hx.1, hx.2]
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨x, hx, e⟩ := intermediate_value_uIcc (f := fun x => p + (q - p) * x) (a := 0) (b := 1) (by fun_prop)
          (show s ∈ uIcc _ _ by simpa using hs)
        rw [uIcc_of_le zero_le_one] at hx
        exact ⟨x, hx, congrArg X.run e⟩
    have hsub := uIcc_subset_Icc hpI hq
    have hsub' := uIcc_subset_Icc hpI (hc.mψ hq)
    rw [e2]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨φ s, ?_, hc.run s (hsub' hs)⟩
      have := (hc.mono.monotoneOn.mono hsub').mapsTo_uIcc hs
      rwa [fix.1, hc.φψ q hq] at this
    · rintro ⟨s, hs, rfl⟩
      refine ⟨ψ s, ?_, by rw [← hc.run _ (hc.mψ (hsub hs)), hc.φψ s (hsub hs)]⟩
      have := ((mono_ψ hc).monotoneOn.mono hsub).mapsTo_uIcc hs
      rwa [fix.2] at this

/-- **The turns between two times**, on the lift. -/
theorem turns {X : Curve} {b : Passage} {φ ψ : ℝ → ℝ} (hb : b.lifts X) (hc : Clk X b φ ψ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : middleTurns X (φ s) (φ t) =
      ⌊((b.pos (N29_5Fin.lt t)).im - (b.pos (N29_5Fin.lt s)).im - (Complex.exp (b.pos (N29_5Fin.lt t))).arg +
        (Complex.exp (b.pos (N29_5Fin.lt s))).arg) / fullTurn⌋ := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have mψ : MapsTo ψ (Ioo 0 1) (Ioo 0 1) := fun x hx => by
    have a := mono_ψ hc h0 (Ioo_subset_Icc_self hx) hx.1
    have b := mono_ψ hc (Ioo_subset_Icc_self hx) h1 hx.2
    have e0 := hc.ψφ 0 h0
    have e1 := hc.ψφ 1 h1
    rw [hc.zero] at e0
    rw [hc.one] at e1
    exact ⟨by rwa [e0] at a, by rwa [e1] at b⟩
  have mφ : MapsTo φ (Ioo 0 1) (Ioo 0 1) := fun x hx => by
    have a := hc.mono h0 (Ioo_subset_Icc_self hx) hx.1
    have b := hc.mono (Ioo_subset_Icc_self hx) h1 hx.2
    exact ⟨by rwa [hc.zero] at a, by rwa [hc.one] at b⟩
  have hθ : X.argLift fun x => (b.pos (N29_5Fin.lt (ψ x))).im := by
    refine ⟨Complex.continuous_im.comp_continuousOn ((N77_2Fin.proper_of_line hb.1).1.cont.comp_continuousOn
      (N29_5Fin.continuousOn_lt.comp (hc.cψ.mono Ioo_subset_Icc_self) mψ)), fun x hx => ?_⟩
    have e : X.run x = pt (Complex.exp (b.pos (N29_5Fin.lt (ψ x)))) := by
      rw [← ex_mid (mψ hx), ← hc.run _ (Ioo_subset_Icc_self (mψ hx)), hc.φψ x (Ioo_subset_Icc_self hx)]
    rw [e]
    refine ⟨OnePoint.coe_ne_infty _, fun h => Complex.exp_ne_zero _ (OnePoint.coe_injective h), ?_⟩
    show cis _ = Complex.exp _ / ‖Complex.exp _‖
    rw [Complex.norm_exp, cis, eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne'), mul_comm, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]
  have r : ∀ {x}, x ∈ Ioo (0 : ℝ) 1 → value (X.run (φ x)) = Complex.exp (b.pos (N29_5Fin.lt x)) := fun {x} hx => by
    rw [hc.run _ (Ioo_subset_Icc_self hx), ex_mid hx]; rfl
  rw [← N77_5RayMeas.turnsMap_eq (N77_2Fin.proper_of_lift hb) (mφ hs) (mφ ht)]
  unfold N77_5RayMeas.turnsMap
  rw [N77_5RayMeas.wind_eq hθ (mφ hs) (mφ ht)]
  simp only [hc.ψφ s (Ioo_subset_Icc_self hs), hc.ψφ t (Ioo_subset_Icc_self ht), r hs, r ht]

/-- The two stubs of one first path on its lift: the time `T` of the first tip and the time `U` of the second one. -/
structure Stb (A D : Curve) (b : Passage) (T U : ℝ) : Prop where
  mT : T ∈ Ioo (0 : ℝ) 1
  mU : U ∈ Ioo (0 : ℝ) 1
  TU : T < U
  tT : ex b T = A.finish
  tU : ex b U = D.start
  uT : ∀ r ∈ I, ex b r = A.finish → r = T
  uU : ∀ r ∈ I, ex b r = D.start → r = U
  trA : ex b '' Icc 0 T = A.trace
  trD : ex b '' Icc U 1 = D.trace

variable {A D : Curve} {j : ℤ} {x x' : DirectedPair}

theorem tail_part {X : Curve} (h : D.rev.Prefix X.rev) : ∃ q ∈ I, X.part 1 q = D.rev := by
  have hF : ContinuousOn (fun x => X.run (1 + (0 - 1) * x)) I := ((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn
  obtain ⟨v, hv, e⟩ := (N11_1FinFin.prefix_iff hF).1 h
  refine ⟨1 - v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
  rw [e]
  refine N1_2.ofFun_congr fun x _ => ?_
  show X.run _ = X.run _
  congr 1
  ring

/-- The tips are finite points different from 0. -/
theorem tips_val (h : keepsStubs A D j x) : ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ A.finish = pt z₁ ∧ D.start = pt z₂ := by
  obtain ⟨-, -, h3, h4⟩ := Sgo.ends_of h
  have key : ∀ p : Sph, p ∉ x.2.trace → ∃ z : ℂ, z ≠ 0 ∧ p = pt z := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact absurd h4 hp
    | coe z => exact ⟨z, fun h0 => hp (by rw [h0]; exact h3), rfl⟩
  obtain ⟨z₁, a1, a2⟩ := key _ h.2.2.2.2.1
  obtain ⟨z₂, b1, b2⟩ := key _ h.2.2.2.2.2.1
  exact ⟨z₁, z₂, a1, b1, a2, b2⟩

/-- **The stubs of two first paths agree on the lifts up to one deck shift.** -/
theorem stubs_shift (hd : Disjoint (innerFill A) (outerFill D)) (h : keepsStubs A D j x) (h' : keepsStubs A D j x') :
    ∃ (n : ℤ) (T U T' U' : ℝ) (θ₁ θ₂ : ℝ → ℝ), Stb A D (heldLift x.1) T U ∧ Stb A D (heldLift x'.1) T' U' ∧
      Same (heldLift x.1) ((heldLift x'.1).translate n) 0 T 0 T' θ₁ ∧ Same (heldLift x.1) ((heldLift x'.1).translate n) U 1 U' 1 θ₂ := by
  obtain ⟨z₁, z₂, hz₁, hz₂, f₁, f₂⟩ := tips_val h
  have hAD : Disjoint A.trace D.trace := hd.mono (trace_fill A) (trace_fill' D)
  have f₂' : D.rev.finish = pt z₂ := by rw [N31_6.finish_rev, f₂]
  -- one path
  have one : ∀ {x : DirectedPair}, keepsStubs A D j x → ∃ (φ ψ : ℝ → ℝ) (q₁ q₂ : ℝ), Clk x.1 (heldLift x.1) φ ψ ∧ q₁ ∈ I ∧ q₂ ∈ I ∧
      x.1.part 0 q₁ = A ∧ x.1.part 1 q₂ = D.rev ∧ Stb A D (heldLift x.1) (ψ q₁) (ψ q₂) ∧ middleTurns x.1 (φ (ψ q₁)) (φ (ψ q₂)) = j := by
    intro x h
    have hl := h.2.2.2.2.2.2.2.1
    obtain ⟨φ, ψ, hc⟩ := exists_clk hl
    obtain ⟨q₁, hq₁, e₁⟩ := h.1
    obtain ⟨q₂, hq₂, e₂⟩ := tail_part h.2.1
    obtain ⟨a1, a2, a3, a4, a5⟩ := tip_time hc (.inl rfl) hq₁ e₁ hz₁ f₁ (by rw [← f₁]; exact h.2.2.1)
    obtain ⟨b1, b2, b3, b4, b5⟩ := tip_time hc (.inr rfl) hq₂ e₂ hz₂ f₂' (by rw [← f₂]; exact h.2.2.2.1)
    rw [uIcc_of_le a1.1.le] at a4
    rw [uIcc_of_ge b1.2.le, N14_1.trace_rev_eq] at b4
    refine ⟨φ, ψ, q₁, q₂, hc, hq₁, hq₂, e₁, e₂, ⟨a1, b1, ?_, by rw [a2, f₁], by rw [b2, f₂], by rw [f₁]; exact a3, by rw [f₂]; exact b3, a4, b4⟩, ?_⟩
    · by_contra hn
      refine absurd (N14_2Fin.start_mem D) (disjoint_left.1 hAD ?_)
      rw [← a4, f₂, ← b2]
      exact ⟨_, ⟨b1.1.le, not_lt.1 hn⟩, rfl⟩
    · have := h.2.2.2.2.2.2.1
      rwa [f₁, f₂, a5, b5] at this
  obtain ⟨φ, ψ, q₁, q₂, hc, hq₁, hq₂, e₁, e₂, S, t⟩ := one h
  obtain ⟨φ', ψ', q₁', q₂', hc', hq₁', hq₂', e₁', e₂', S', t'⟩ := one h'
  have hl := h.2.2.2.2.2.2.2.1
  have hl' := h'.2.2.2.2.2.2.2.1
  rw [turns hl hc S.mT S.mU] at t
  rw [turns hl' hc' S'.mT S'.mU] at t'
  have k₁ : Complex.exp ((heldLift x.1).pos (N29_5Fin.lt (ψ q₁))) = z₁ :=
    OnePoint.coe_injective ((ex_mid S.mT).symm.trans (S.tT.trans f₁))
  have k₂ : Complex.exp ((heldLift x.1).pos (N29_5Fin.lt (ψ q₂))) = z₂ :=
    OnePoint.coe_injective ((ex_mid S.mU).symm.trans (S.tU.trans f₂))
  have k₁' : Complex.exp ((heldLift x'.1).pos (N29_5Fin.lt (ψ' q₁'))) = z₁ :=
    OnePoint.coe_injective ((ex_mid S'.mT).symm.trans (S'.tT.trans f₁))
  have k₂' : Complex.exp ((heldLift x'.1).pos (N29_5Fin.lt (ψ' q₂'))) = z₂ :=
    OnePoint.coe_injective ((ex_mid S'.mU).symm.trans (S'.tU.trans f₂))
  obtain ⟨n, hn⟩ := deck_of_exp (k₁.trans k₁'.symm)
  obtain ⟨m, hm⟩ := deck_of_exp (k₂.trans k₂'.symm)
  -- one shift for both stubs
  have hmn : m = n := by
    rw [k₁, k₂] at t
    rw [k₁', k₂'] at t'
    have i1 := congrArg Complex.im hn
    have i2 := congrArg Complex.im hm
    have im : ∀ (k : ℤ) (w : ℂ), (deck k w).im = w.im + fullTurn * k := fun k w => by simp [deck]
    rw [im] at i1 i2
    have hf : fullTurn ≠ 0 := by unfold fullTurn; positivity
    rw [i1, i2] at t
    rw [show ∀ a b c d e f : ℝ, (a + fullTurn * b - (c + fullTurn * d) - e + f) / fullTurn = (a - c - e + f) / fullTurn + (b - d) from
      fun a b c d e f => by field_simp; ring] at t
    rw [show ((m : ℝ) - n) = ((m - n : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast, t'] at t
    omega
  subst hmn
  have hln := lift_shift hl' m
  refine ⟨m, ψ q₁, ψ q₂, ψ' q₁', ψ' q₂', ?_⟩
  -- each stub
  have uniq : ∀ {r r' s s' : ℝ} {z : ℂ}, z ≠ 0 → (∀ r ∈ I, ex (heldLift x.1) r = pt z → r = s) → (∀ r ∈ I, ex (heldLift x'.1) r = pt z → r = s') →
      (heldLift x.1).pos (N29_5Fin.lt s) = deck m ((heldLift x'.1).pos (N29_5Fin.lt s')) → r ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioo (0 : ℝ) 1 →
      Complex.exp ((heldLift x.1).pos (N29_5Fin.lt r)) = z → Complex.exp (((heldLift x'.1).translate m).pos (N29_5Fin.lt r')) = z →
      (heldLift x.1).pos (N29_5Fin.lt r) = ((heldLift x'.1).translate m).pos (N29_5Fin.lt r') := by
    intro r r' s s' z _ u u' e hr hr' h1 h2
    rw [u r (Ioo_subset_Icc_self hr) (by rw [ex_mid hr, h1]),
      u' r' (Ioo_subset_Icc_self hr') (by rw [← ex_shift _ m, ex_mid hr', h2]), e]
    rfl
  have uT := S.uT; have uT' := S'.uT; have uU := S.uU; have uU' := S'.uU
  rw [f₁] at uT uT'
  rw [f₂] at uU uU'
  obtain ⟨T, T', θ₁, mT, mT', eT, zT, c1, c2, c3, c4, c5, c6, -⟩ := half_stub hc hln (Or.inl rfl) hq₁ hq₁' e₁ e₁' hz₁ f₁
    fun r hr r' hr' => uniq hz₁ uT uT' hn hr hr'
  obtain ⟨U, U', θ₂, mU, mU', eU, zU, d1, d2, d3, d4, d5, d6, -⟩ := half_stub hc hln (Or.inr rfl) hq₂ hq₂' e₂ e₂' hz₂ f₂'
    fun r hr r' hr' => uniq hz₂ uU uU' hm hr hr'
  have eT' : T' = ψ' q₁' := uT' _ (Ioo_subset_Icc_self mT') (by
    rw [← ex_shift _ m, ← c4, c5 T right_mem_uIcc, ex_mid mT, zT])
  have eU' : U' = ψ' q₂' := uU' _ (Ioo_subset_Icc_self mU') (by
    rw [← ex_shift _ m, ← d4, d5 U right_mem_uIcc, ex_mid mU, zU])
  subst eT eU
  rw [uIcc_of_le mT.1.le] at c1 c2 c5
  rw [uIcc_of_ge mU.2.le] at d1 d2 d5
  refine ⟨θ₁, θ₂, S, S', ?_, ?_⟩
  · rw [← eT']
    exact mk_same hl.1 hln.1 mT.1 (Icc_subset_Icc_right mT.2.le) c1 c2 c3 c4 mT'.1.le c5 ⟨⟨mT.1.le, le_rfl⟩, mT⟩ c6
  · rw [← eU']
    exact mk_same hl.1 hln.1 mU.2 (Icc_subset_Icc_left mU.1.le) d1 d2 d4 d3 mU'.2.le d5 ⟨⟨le_rfl, mU.2.le⟩, mU⟩ d6

end IGBlueprint.Lib.N77_5FinPrd.Fgo
