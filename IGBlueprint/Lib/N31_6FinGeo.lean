import IGBlueprint.Lib.N31_6FinDefs

/-!
# Node 31.6: the strip between two lifts of the third ray

`gapOnce`, `tailIndex`, `follow`, `tailShift`: a ray does not share its own tail at two different
times, so different lifts of it have no common arc (`no_run`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N31_6Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {e : PlaneRay} {v : ℂ} {c : ℤ}

/-! ### Order of the lifts -/

theorem line_turn (e : PlaneRay) (i n : ℤ) (t : ℝ) : line e (i + n) t = line e i t + turn n :=
  line_add e i n t

theorem shift_sides (he : Nice e) (i n : ℤ) (q : ℂ) :
    (q + turn n ∈ upSet (line e (i + n)) ↔ q ∈ upSet (line e i)) ∧
      (q + turn n ∈ downSet (line e (i + n)) ↔ q ∈ downSet (line e i)) := by
  refine N29_1.sides_translate (properLine he i) (properLine he (i + n)) (w := turn n) ?_ q
  rw [← range_comp]
  exact congrArg range (funext fun t => line_turn e i n t)

theorem Hub.down_le (H : Hub e v) {m m' : ℤ} (h : m ≤ m') :
    downSet (line e m) ⊆ downSet (line e m') :=
  (monotone_int_of_le_succ (f := fun m => downSet (line e m)) H.mono) h

theorem Hub.up_le (H : Hub e v) {m m' : ℤ} (h : m ≤ m') :
    upSet (line e m') ⊆ upSet (line e m) :=
  up_sub (properLine H.nice m) (properLine H.nice m') (H.down_le h)

theorem not_up_down (he : Nice e) {i : ℤ} {p : ℂ} (h : p ∈ upSet (line e i))
    (h' : p ∈ closure (downSet (line e i))) : False := by
  obtain ⟨hU, -, hdis, -⟩ := (properLine he i).sides
  exact Set.disjoint_left.1 (hdis.closure_right hU) h h'

theorem not_down_up (he : Nice e) {i : ℤ} {p : ℂ} (h : p ∈ downSet (line e i))
    (h' : p ∈ closure (upSet (line e i))) : False := by
  obtain ⟨-, hD, hdis, -⟩ := (properLine he i).sides
  exact Set.disjoint_left.1 (hdis.symm.closure_right hD) h h'

theorem gapOnce : GapOnce := by
  intro e v H c p n hp hq
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have h1 := (shift_sides H.nice (c + 1) n p).2.2 hp.2
    exact (not_down_up H.nice (H.down_le (show c + 1 + n ≤ c by omega) h1) hq.1).elim
  · exact hn
  · have h1 := (shift_sides H.nice c n p).1.2 hp.1
    exact (not_up_down H.nice (H.up_le (show c + 1 ≤ c + n by omega) h1) hq.2).elim

theorem mem_range_of_closures (he : Nice e) {i : ℤ} {p : ℂ} (h : p ∈ closure (upSet (line e i)))
    (h' : p ∈ closure (downSet (line e i))) : p ∈ range (line e i) := by
  obtain ⟨-, -, -, hcov, -⟩ := (properLine he i).sides
  by_contra hn
  have h1 : p ∈ upSet (line e i) ∪ downSet (line e i) := by rw [hcov]; exact hn
  exact h1.elim (fun h2 => not_up_down he h2 h') fun h2 => not_down_up he h2 h

/-- A point of the closed strip off its two walls is in the open strip. -/
theorem gap_of_strip (he : Nice e) {p : ℂ} (h : p ∈ Strip e c) (h1 : p ∉ range (line e c))
    (h2 : p ∉ range (line e (c + 1))) : p ∈ Gap e c := by
  obtain ⟨-, -, -, hcov, -⟩ := (properLine he c).sides
  obtain ⟨-, -, -, hcov', -⟩ := (properLine he (c + 1)).sides
  have h3 : p ∈ upSet (line e c) ∪ downSet (line e c) := by rw [hcov]; exact h1
  have h4 : p ∈ upSet (line e (c + 1)) ∪ downSet (line e (c + 1)) := by rw [hcov']; exact h2
  exact ⟨h3.resolve_right fun h5 => not_down_up he h5 h.1,
    h4.resolve_left fun h5 => not_up_down he h5 h.2⟩

/-! ### Different lifts have no common arc -/

theorem no_run (H : Hub e v) {m m' : ℤ} (hm : m ≠ m') {p q : ℝ} (hpq : p < q) :
    ¬ line e m '' Icc p q ⊆ range (line e m') := by
  intro h
  have hr := H.nice.ridge v
  obtain ⟨t, -, s, hs, h1⟩ := exists_run (z := v) (properLine H.nice m')
    (properLine H.nice m).cont (fun t => by rw [prj_line H.nice]; exact hr.arc t) hpq h
  have h2 : pos e v s = pos e v t := by
    have := prj_eq (z := v) hs
    rwa [prj_line H.nice, prj_line H.nice] at this
  rw [prj_line H.nice, prj_line H.nice] at h1
  obtain rfl := mat_self hr (mat_of_rule hr hr H.self (h1.resolve_right (H.self s t h2).norev))
  have h3 : line e m' s = line e m s + turn (m' - m) := by
    rw [← line_turn]; congr 1; ring
  rw [hs, left_eq_add] at h3
  unfold turn fullTurn at h3
  have h4 : ((m' - m : ℤ) : ℂ) = 0 := by
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h3
  have h5 : m' - m = 0 := by exact_mod_cast h4
  omega

theorem tailIndex : TailIndex := by
  rintro e v H l l' m m' n s t hs ht ⟨s₁, hs₁, t₁, τ₁, hm₁, hb₁, h1⟩ ⟨s₂, hs₂, t₂, τ₂, -, -, h2⟩
    ⟨E, hE⟩
  by_contra hne
  set r₂ := E.symm ⟨max t s₂, le_max_left _ _, max_lt ht.2 hs₂.2⟩ with hr₂
  set r₀ := max s₁ r₂ with hr₀
  have h01 : r₀ < 1 := max_lt hs₁.2 r₂.2.2
  have hr₀' : r₀ ∈ Ico s₁ 1 := ⟨le_max_left _ _, h01⟩
  have hr₁' : (r₀ + 1) / 2 ∈ Ico s₁ 1 := ⟨by linarith [hr₀'.1], by linarith⟩
  refine no_run H hne (hm₁ hr₀' hr₁' (by linarith)) ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, hr, rfl⟩ := hb₁.surjOn (mem_Ici.2 ((mem_Ici.1 (hb₁.mapsTo hr₀')).trans hy.1))
  have h3 : r₀ ≤ r := (hm₁.le_iff_le hr₀' hr).1 hy.1
  have h4 : (r₂ : ℝ) ≤ r := (le_max_right _ _).trans h3
  have hrs : r ∈ Ico s 1 := ⟨r₂.2.1.trans h4, hr.2⟩
  have h5 : s₂ ≤ (E ⟨r, hrs⟩ : ℝ) := by
    have h6 := E.monotone (show r₂ ≤ ⟨r, hrs⟩ from h4)
    rw [hr₂, E.apply_symm_apply] at h6
    exact (le_max_right _ _).trans h6
  refine ⟨τ₂ (E ⟨r, hrs⟩), ?_⟩
  rw [line_turn, ← h2 _ ⟨h5, (E ⟨r, hrs⟩).2.2⟩, ← h1 r hr]
  exact (hE ⟨r, hrs⟩).symm

/-! ### Clocks -/

theorem continuous_ck {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) : Continuous (ck hx) := by
  have h1 : Continuous N24_5Ray.sig := by
    unfold N24_5Ray.sig
    exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x => by positivity
  exact continuous_subtype_val.comp ((N4_3Rep.Phi_continuous _).comp (h1.subtype_mk _))

/-- The clock on a terminal part. -/
def ckI {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) (s : ℝ) : Ici s ≃o Ico (ck hx s) 1 :=
  StrictMono.orderIsoOfSurjective
    (fun r => ⟨ck hx r, (ck_strictMono hx).monotone r.2, (ck_mem hx r).2⟩)
    (fun _ _ h => ck_strictMono hx h) fun q => by
      obtain ⟨r, hr⟩ := exists_ck hx (q := q) ⟨(ck_mem hx s).1.trans_le q.2.1, q.2.2⟩
      exact ⟨⟨r, (ck_strictMono hx).le_iff_le.1 (hr ▸ q.2.1)⟩, Subtype.ext hr⟩

theorem ckI_apply {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) (s : ℝ) (r : Ici s) :
    ((ckI hx s r : Ico (ck hx s) 1) : ℝ) = ck hx r := rfl

theorem run_ckI {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) (s : ℝ) (q : Ico (ck hx s) 1) :
    (crv x u).run q = pt (x ((ckI hx s).symm q)) := by
  rw [← run_ck hx, ← ckI_apply hx s, OrderIso.apply_symm_apply]

theorem ck_sub {x : ℝ → ℂ} {u : ℂ} (hx : Ridge x u) {s : ℝ} (q : Ico (ck hx s) 1) :
    (q : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨(ck_mem hx s).1.le.trans q.2.1, q.2.2⟩

theorem exp_line (he : Nice e) (i : ℤ) (t : ℝ) : Complex.exp (line e i t) + v = pos e v t :=
  congrFun (prj_line he i v) t

theorem tailed_of_iso {l : ℝ → ℂ} {m : ℤ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (G : Ico s 1 ≃o Ici t) (h : ∀ r : Ico s 1, l r = line e m (G r)) : Tailed l e m := by
  classical
  let τ : ℝ → ℝ := fun r => if hr : r ∈ Ico s 1 then G ⟨r, hr⟩ else 0
  have hτ : ∀ r (hr : r ∈ Ico s 1), τ r = G ⟨r, hr⟩ := fun r hr => dite_eq_left hr
  have hm : StrictMonoOn τ (Ico s 1) := fun p hp q hq hpq => by
    rw [hτ p hp, hτ q hq]
    exact G.strictMono (show (⟨p, hp⟩ : Ico s 1) < ⟨q, hq⟩ from hpq)
  refine ⟨s, hs, t, τ, hm, ⟨fun r hr => by rw [hτ r hr]; exact (G ⟨r, hr⟩).2, hm.injOn,
    fun y hy => ?_⟩, fun r hr => by rw [hτ r hr]; exact h ⟨r, hr⟩⟩
  exact ⟨G.symm ⟨y, hy⟩, (G.symm ⟨y, hy⟩).2, by rw [hτ _ (G.symm ⟨y, hy⟩).2]; simp⟩

theorem follow : Follow := by
  rintro e v x u c l H hx hl ⟨s, t, F, hF⟩
  let G := (ckI hx s).symm.trans F
  have : PreconnectedSpace (Ico (ck hx s) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  have hc1 : Continuous fun r : Ico (ck hx s) 1 => l r :=
    hl.lift.cont.comp_continuous continuous_subtype_val fun r => ck_sub hx r
  have hc2 : Continuous fun r : Ico (ck hx s) 1 => line e 0 (G r) :=
    (properLine H.nice 0).cont.comp (continuous_subtype_val.comp G.continuous)
  obtain ⟨n, hn⟩ := lifts_differ hc1 hc2 (fun r => by
    refine add_right_cancel (b := v) (OnePoint.coe_injective ((hl.lift.val r (ck_sub hx r)).trans ?_))
    rw [exp_line H.nice, run_ckI]
    exact congrArg pt (hF _).symm) ⟨ck hx s, le_rfl, (ck_mem hx s).2⟩
  have hn' : ∀ r : Ico (ck hx s) 1, l r = line e n (G r) := fun r => by
    rw [hn r, ← line_turn, zero_add]
  have hstrip : ∀ y, t ≤ y → line e n y ∈ Strip e c := fun y hy => by
    have h1 := hl.strip _ (ck_sub hx (G.symm ⟨y, hy⟩))
    rw [hn', G.apply_symm_apply] at h1
    exact h1
  have hcl := (properLine H.nice n).subset_closure_sides
  have h1 : n = c ∨ n = c + 1 := by
    by_contra hcon
    push Not at hcon
    rcases lt_or_ge n c with h2 | h2
    · refine no_run H hcon.1 (show t < t + 1 by linarith) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mem_range_of_closures H.nice (hstrip y hy.1).1
        (closure_mono (H.down_le h2.le) (hcl ⟨y, rfl⟩).2)
    · refine no_run H hcon.2 (show t < t + 1 by linarith) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mem_range_of_closures H.nice
        (closure_mono (H.up_le (by omega)) (hcl ⟨y, rfl⟩).1) (hstrip y hy.1).2
  rcases h1 with rfl | rfl
  · exact ⟨0, tailed_of_iso (ck_mem hx s) G (by simpa using hn')⟩
  · exact ⟨1, tailed_of_iso (ck_mem hx s) G (by simpa using hn')⟩

theorem tailShift : TailShift := by
  rintro v x u y w l l' s t hx hy hl hl' ⟨F, hF⟩
  let G := ((ckI hx s).symm.trans F).trans (ckI hy t)
  have : PreconnectedSpace (Ico (ck hx s) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  obtain ⟨n, hn⟩ := lifts_differ
    (hl.cont.comp_continuous continuous_subtype_val fun r : Ico (ck hx s) 1 => ck_sub hx r)
    (hl'.cont.comp_continuous (continuous_subtype_val.comp G.continuous)
      fun r : Ico (ck hx s) 1 => ck_sub hy (G r)) (fun r => by
    refine add_right_cancel (b := v) (OnePoint.coe_injective ?_)
    refine (hl.val r (ck_sub hx r)).trans (Eq.trans ?_ (hl'.val (G r) (ck_sub hy (G r))).symm)
    rw [run_ckI, run_ckI]
    refine congrArg pt ?_
    rw [← hF]
    simp [G]) ⟨ck hx s, le_rfl, (ck_mem hx s).2⟩
  exact ⟨n, G, hn⟩

end IGBlueprint.Lib.N31_6Fin
