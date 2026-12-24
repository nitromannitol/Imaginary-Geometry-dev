import IGBlueprint.Lib.N11_4ShbPth
import IGBlueprint.Lib.N19_3FinArc

/-! # Node 11.4, the middle of a walk, `LawPart`: the paths of the rule in one environment

`link`: they start where the crossing ends. `Hist.uniq`: along one simple walk there is at most one path after `n` strokes. `Hist.down`: a walk which goes along a
path after `n'` strokes goes along one after `n < n'` strokes, at which the rule draws on. `mk_lt`: where the value of the wall changes there is a mark. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Env Ref see Rule Over wal rdg ded wnd)
open IGBlueprint.Lib.N11_4Sdg (sd BedOf)
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N7_3Fin (start_mem finish_mem trace_join)

/-! ### The marks of the wall -/

/-- The number of the marks up to `r`. -/
def nmk (w : Wall) (r : ℝ) : ℕ := (Finset.univ.filter fun i : w.Idx => w.pos i ≤ r).card

theorem mk_le (w : Wall) (r : ℝ) : nmk w r ≤ w.steps.length := (Finset.card_le_univ _).trans (by simp)

theorem mk_mono (w : Wall) {r r' : ℝ} (h : r ≤ r') : nmk w r ≤ nmk w r' :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans h

theorem mk_lt (w : Wall) {r r' : ℝ} (h : r ≤ r') (hv : w.val r ≠ w.val r') : nmk w r < nmk w r' := by
  refine lt_of_le_of_ne (mk_mono w h) fun e => hv ?_
  have h1 : (Finset.univ.filter fun i : w.Idx => w.pos i ≤ r) = Finset.univ.filter fun i : w.Idx => w.pos i ≤ r' :=
    Finset.eq_of_subset_of_card_le (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans h) e.ge
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (w.pos i ≤ r) ↔ (w.pos i ≤ r') := by
    have := Finset.ext_iff.1 h1 i
    simpa using this
  exact if_congr h2 rfl rfl

variable {A : Scheme} {Φ : Strand A}

theorem start_near (e : End) (d : ℝ) : e.turn (pt 0) ∈ e.near d := by
  refine Or.inl ?_
  cases e
  · rfl
  · exact N3_2.exchange_exchange _

theorem fp_zero {x y : Curve} {w : Wall} {φ : SphereMap} (b : BedOf Φ x y w φ) (t : Side) : fp t φ 0 = Φ.a.turn (pt 0) := by
  show φ (realPt (_ * 0)) = _
  rw [mul_zero, N7_3Fin.realPt_zero]; exact b.zero

/-! ### The rule in one environment -/

/-- What is used of the rule. -/
structure One (Φ : Strand A) (w : Wall) (φ : SphereMap) (r : Rule Ref) (F : Set (Ref × Curve)) (v : View) (x y : Curve) (n : ℕ) (B : ℝ) : Prop where
  geo : Geo Φ
  ex : resX v = x
  ey : resY Φ.i v = y
  spot : Spot Φ n B x y w φ
  disj : ∀ z ∈ F, z ∉ r.Lv
  box : Boxed Φ.i Φ.a Φ.u → ∀ y : Env, r.ini (see y) = Curve.const y.2.1.finish

/-- The environments of `envS`, for fixed `x`, `y`, with what the rule says there. -/
structure Good (Φ : Strand A) (w : Wall) (φ : SphereMap) (r : Rule Ref) (F : Set (Ref × Curve)) (v : View) (x y : Curve) (u : Curve × Curve) : Prop where
  start : Start Φ x y w φ u
  free : ¬Boxed Φ.i Φ.a Φ.u → ∀ r₀, 0 ≤ r₀ → fp (sd Φ) φ r₀ ∈ Φ.W Φ.a →
    (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → ∃ r₁, Stop Φ w φ r₀ r₁ ∧ r.ini (see (v, u)) = leg (sd Φ) φ r₀ r₁
  gate : ∀ m σ, σ.finish ∈ Φ.V Φ.b → r.nx ((see (v, u), m), σ) = m.join σ
  foot : ∀ m σ, σ.finish ∈ wal Φ y → σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → ∃ r₀ r₁, 0 ≤ r₀ ∧
    fp (sd Φ) φ r₀ = σ.finish ∧ Stop Φ w φ r₀ r₁ ∧ r.nx ((see (v, u), m), σ) = (m.join σ).join (leg (sd Φ) φ r₀ r₁)
  live : ∀ n m, Hist Φ r (v, u) n m → ((see (v, u), m) ∈ r.Lv ↔ m.finish ∉ Φ.V Φ.b ∧ Keep Φ y u m)
  arcs : ∀ n m, Hist Φ r (v, u) n m → ((see (v, u), m) ∈ F ↔ Over Φ y u m)

variable {n : ℕ} {B : ℝ} {w : Wall} {φ : SphereMap} {r : Rule Ref} {F : Set (Ref × Curve)} {v : View} {x y c m m' σ σ' R : Curve} {u : Curve × Curve} {j j' : ℕ}

theorem One.legs (O : One Φ w φ r F v x y n B) (r₀ r₁ : ℝ) : (leg (sd Φ) φ r₀ r₁).start = fp (sd Φ) φ r₀ ∧ (leg (sd Φ) φ r₀ r₁).finish = fp (sd Φ) φ r₁ ∧
    (r₀ ≤ r₁ → (leg (sd Φ) φ r₀ r₁).trace = fp (sd Φ) φ '' Icc r₀ r₁) := leg_facts (sd Φ) (lane_of O.spot.mid.1 O.spot.bd.bed).chart.2 r₀ r₁

/-- After a stroke: the path with the stroke, and then perhaps the way along the flank. -/
theorem One.after (O : One Φ w φ r F v x y n B) (g : Good Φ w φ r F v x y u) (hc : Cut Φ x y u m σ) :
    (σ.finish ∈ Φ.V Φ.b ∧ r.nx ((see (v, u), m), σ) = m.join σ) ∨ (σ.finish ∉ Φ.V Φ.b ∧ σ.finish ∈ ded Φ y ∧ σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧
      ∃ r₀ r₁, 0 < r₀ ∧ fp (sd Φ) φ r₀ = σ.finish ∧ Stop Φ w φ r₀ r₁ ∧ r.nx ((see (v, u), m), σ) = (m.join σ).join (leg (sd Φ) φ r₀ r₁)) := by
  by_cases hV : σ.finish ∈ Φ.V Φ.b
  · exact Or.inl ⟨hV, g.gate m σ hV⟩
  · obtain ⟨-, h7, -⟩ | ⟨h7, h9, h8, -⟩ := hc.stop
    · exact absurd h7 hV
    obtain ⟨r₀, r₁, h0, e0, hst, e⟩ := g.foot m σ h7 h8
    refine Or.inr ⟨hV, h9, h8, r₀, r₁, lt_of_le_of_ne h0 fun e1 => h8 (Or.inl ?_), e0, hst, e⟩
    rw [← e0, ← e1, fp_zero O.spot.bd.bed]
    exact start_near _ _

theorem One.next (O : One Φ w φ r F v x y n B) (g : Good Φ w φ r F v x y u) (hc : Cut Φ x y u m σ) : (m.join σ).Prefix (r.nx ((see (v, u), m), σ)) := by
  obtain ⟨-, e⟩ | ⟨-, -, -, r₀, r₁, -, e0, -, e⟩ := O.after g hc
  · rw [e]; exact pre_refl _
  · rw [e]; exact N10_9Fin.prefix_join ((join_finish hc.start.symm).trans (e0.symm.trans (O.legs r₀ r₁).1.symm))

/-- The way along the flank up to the gate ends where the crossing ends. -/
theorem leg_front (O : One Φ w φ r F v x y n B) {r₀ : ℝ} (h0 : 0 ≤ r₀) (hW : fp (sd Φ) φ r₀ ∈ Φ.W Φ.a) (hf : ∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) :
    (Φ.front (leg (sd Φ) φ 0 r₀)).1.finish = fp (sd Φ) φ r₀ := by
  rw [(front_path O.geo _).2]
  obtain ⟨-, l2, l3⟩ := O.legs 0 r₀
  set c := leg (sd Φ) φ 0 r₀
  have h1 : (Φ.path c).finish ∈ Φ.W Φ.a := by
    show (c.part 0 _).finish ∈ _
    rw [N1_1J.part_finish]
    exact N19_3Fin.run_first (O.geo.W_closed _) ⟨zero_le_one, le_rfl⟩ (show c.finish ∈ _ by rw [l2]; exact hW)
  have h2 : (Φ.path c).finish ∈ c.trace := pre_sub (thr_pre c _) (finish_mem _)
  rw [l3 h0] at h2
  obtain ⟨q, hq, e⟩ := h2
  rw [← e] at h1 ⊢
  exact congrArg _ (hq.2.eq_or_lt.resolve_right fun h => hf q hq.1 h h1)

/-- **The paths start where the crossing ends.** -/
theorem One.link (O : One Φ w φ r F v x y n B) (g : Good Φ w φ r F v x y u) (h : Hist Φ r (v, u) j m) : m.start = u.1.finish := by
  induction h with
  | zero =>
    by_cases hb : Boxed Φ.i Φ.a Φ.u
    · rw [O.box hb]; exact const_start _
    · obtain ⟨r₀, h0, hW, hf, hu⟩ := g.start.free hb
      obtain ⟨r₁, -, e⟩ := g.free hb r₀ h0 hW hf
      rw [e, (O.legs r₀ r₁).1, ← hu]
      exact (leg_front O h0 hW hf).symm
  | succ j m σ _ _ _ hc ih =>
    rw [show resX (v, u).1 = x from O.ex, show resY Φ.i (v, u).1 = y from O.ey] at hc
    rw [← pre_start (O.next g hc), join_start hc.start.symm]
    exact ih

/-- The step of `Hist` with the names of the environment. -/
theorem One.hist_succ (O : One Φ w φ r F v x y n B) (h : Hist Φ r (v, u) (j + 1) m') : ∃ m σ, Hist Φ r (v, u) j m ∧ m.finish ∉ Φ.V Φ.b ∧ Keep Φ y u m ∧
    Cut Φ x y u m σ ∧ m' = r.nx ((see (v, u), m), σ) := by
  generalize hk : j + 1 = k at h
  cases h with
  | zero => cases hk
  | succ j₁ m σ h1 h2 h3 h4 =>
    cases hk
    rw [show resY Φ.i (v, u).1 = y from O.ey] at h3 h4
    rw [show resX (v, u).1 = x from O.ex] at h4
    exact ⟨m, σ, h1, h2, h3, h4, rfl⟩

theorem One.succ (O : One Φ w φ r F v x y n B) (h1 : Hist Φ r (v, u) j m) (h2 : m.finish ∉ Φ.V Φ.b) (h3 : Keep Φ y u m) (h4 : Cut Φ x y u m σ) :
    Hist Φ r (v, u) (j + 1) (r.nx ((see (v, u), m), σ)) :=
  .succ j m σ h1 h2 (by rw [show resY Φ.i (v, u).1 = y from O.ey]; exact h3)
    (by rw [show resX (v, u).1 = x from O.ex, show resY Φ.i (v, u).1 = y from O.ey]; exact h4)

/-! ### One walk -/

theorem cut_prefix (h : Cut Φ x y u m σ) (h' : Cut Φ x y u m σ') (hp : σ.Prefix σ') : σ = σ' := by
  refine pre_last h'.simple hp (h'.first ⟨pre_sub hp (finish_mem _), ?_⟩)
  rcases h.stop with h1 | h1
  · exact Or.inl h1.2.1
  · exact Or.inr ⟨h1.1, h1.2.1, by rw [h'.start, ← h.start]; exact start_ne h.simple⟩

theorem goes_join (G : Geo Φ) (hm : (Φ.path c).finish = m.start) (hs : m.finish = σ.start) : way (Φ.front c) (m.join σ) = ((Φ.path c).join m).join σ := by
  rw [way_eq G, N8_2Arc.join_assoc hm hs]

/-- Two strokes from one path along one walk are equal. -/
theorem cut_uniq (G : Geo Φ) (hm : (Φ.path c).finish = m.start) (h : Cut Φ x y u m σ) (h' : Cut Φ x y u m σ') (hp : Goes Φ c (m.join σ))
    (hp' : Goes Φ c (m.join σ')) : σ = σ' := by
  have aux : ∀ {σ σ' : Curve}, Cut Φ x y u m σ → Cut Φ x y u m σ' → (way (Φ.front c) (m.join σ)).Prefix (way (Φ.front c) (m.join σ')) → σ = σ' := by
    intro σ σ' h h' hp
    rw [goes_join G hm h.start.symm, goes_join G hm h'.start.symm] at hp
    exact cut_prefix h h' (cancel ((join_finish hm).trans h.start.symm) ((join_finish hm).trans h'.start.symm) hp)
  rcases pre_total hp hp' with h1 | h1
  · exact aux h h' h1
  · exact (aux h' h h1).symm

/-- The walk `c` in its environment. -/
structure At (Φ : Strand A) (w : Wall) (φ : SphereMap) (r : Rule Ref) (F : Set (Ref × Curve)) (v : View) (x y : Curve) (n : ℕ) (B : ℝ) (c : Curve) : Prop where
  one : One Φ w φ r F v x y n B
  good : Good Φ w φ r F v x y (Φ.front c)

theorem At.link (a : At Φ w φ r F v x y n B c) (h : Hist Φ r (v, Φ.front c) j m) : (Φ.path c).finish = m.start :=
  (front_path a.one.geo c).2.symm.trans (a.one.link a.good h).symm

theorem At.back (a : At Φ w φ r F v x y n B c) (h : Hist Φ r (v, Φ.front c) j m) (hc : Cut Φ x y (Φ.front c) m σ)
    (hg : Goes Φ c (r.nx ((see (v, Φ.front c), m), σ))) : Goes Φ c (m.join σ) ∧ Goes Φ c m := by
  have h1 := a.link h
  have h2 := goes_pre a.one.geo (h1.trans (join_start hc.start.symm).symm) (a.one.next a.good hc) hg
  exact ⟨h2, goes_pre a.one.geo h1 (N10_9Fin.prefix_join hc.start.symm) h2⟩

/-- **After `j` strokes there is only one path along a walk.** -/
theorem At.uniq (a : At Φ w φ r F v x y n B c) : ∀ {j : ℕ} {m m' : Curve}, Hist Φ r (v, Φ.front c) j m → Hist Φ r (v, Φ.front c) j m' →
    Goes Φ c m → Goes Φ c m' → m = m'
  | 0, m, m', h, h', _, _ => by cases h; cases h'; rfl
  | j + 1, m, m', h, h', hg, hg' => by
    obtain ⟨m₁, σ, h1, -, -, h4, rfl⟩ := a.one.hist_succ h
    obtain ⟨m₁', σ', h1', -, -, h4', rfl⟩ := a.one.hist_succ h'
    obtain ⟨g1, g2⟩ := a.back h1 h4 hg
    obtain ⟨g1', g2'⟩ := a.back h1' h4' hg'
    have e := a.uniq h1 h1' g2 g2'
    subst e
    rw [cut_uniq a.one.geo (a.link h1) h4 h4' g1 g1']

/-- A walk which goes along a path goes along the earlier ones. -/
theorem At.down (a : At Φ w φ r F v x y n B c) (hj : j < j') (h : Hist Φ r (v, Φ.front c) j' m) (hg : Goes Φ c m) :
    ∃ m', Hist Φ r (v, Φ.front c) j m' ∧ Goes Φ c m' ∧ (see (v, Φ.front c), m') ∈ r.Lv := by
  induction j' generalizing m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ j' ih =>
    obtain ⟨m₁, σ, h1, h2, h3, h4, rfl⟩ := a.one.hist_succ h
    obtain ⟨-, g2⟩ := a.back h1 h4 hg
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | h5
    · exact ⟨m₁, h1, g2, (a.good.live _ _ h1).2 ⟨h2, h3⟩⟩
    · exact ih h5 h1 g2

/-- The number of strokes of an arc is unique. -/
theorem At.level (a : At Φ w φ r F v x y n B c) (h : Hist Φ r (v, Φ.front c) j m) (h' : Hist Φ r (v, Φ.front c) j' m') (hg : Goes Φ c m) (hg' : Goes Φ c m')
    (hF : (see (v, Φ.front c), m) ∈ F) (hF' : (see (v, Φ.front c), m') ∈ F) : j = j' := by
  have aux : ∀ {j j' : ℕ} {m m' : Curve}, Hist Φ r (v, Φ.front c) j m → Hist Φ r (v, Φ.front c) j' m' → Goes Φ c m → Goes Φ c m' →
      (see (v, Φ.front c), m) ∈ F → ¬j < j' := fun h h' hg hg' hF hj => by
    obtain ⟨m₁, h1, h2, h3⟩ := a.down hj h' hg'
    rw [a.uniq h1 h h2 hg] at h3
    exact a.one.disj _ hF h3
  exact le_antisymm (not_lt.1 (aux h' h hg' hg hF')) (not_lt.1 (aux h h' hg hg' hF))

end IGBlueprint.Lib.N11_4Shb
