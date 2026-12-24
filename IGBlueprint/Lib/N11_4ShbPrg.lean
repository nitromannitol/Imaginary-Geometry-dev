import IGBlueprint.Lib.N11_4ShbHst
import IGBlueprint.Lib.N11_4ShbTip

/-! # Node 11.4, the middle of a walk, `LawPart`: one walk

`Nice`: what holds for almost every walk with a departure. `Nice.fwd`, `Nice.bwd`: the paths after `j + 1` strokes along the walk are the paths after `j` strokes
with one more stroke. `Nice.arc`: the arc of a walk of `Mid` is a path of the rule after at most `n + 1` strokes. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt Env Ref see Rule Over Stroke wal rdg ded wnd)
open IGBlueprint.Lib.N11_4Sdg (sd BedOf)
open IGBlueprint.Lib.N7_3Fin (start_mem finish_mem trace_join)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {n : ℕ} {B : ℝ} {w : Wall} {φ : SphereMap} {r : Rule Ref} {F : Set (Ref × Curve)} {v : View}
  {x y c m m' σ P S : Curve} {j : ℕ}

/-- A beginning of a simple curve which has its last point is the whole curve. -/
theorem pre_end (hS : S.Simple) (h : P.Prefix S) (e : S.finish ∈ P.trace) : P = S := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [N15_1.trace_part S le_rfl ht.1 ht.2] at e
  obtain ⟨s, hs, h1⟩ := e
  have h2 : s = 1 := hS ⟨hs.1, hs.2.trans ht.2⟩ ⟨zero_le_one, le_rfl⟩ h1
  have h3 : t = 1 := le_antisymm ht.2 (h2 ▸ hs.2)
  rw [h3, N1_1.part_zero_one]

/-- What holds for one environment. -/
structure Env1 (Φ : Strand A) (x y : Curve) (w : Wall) (φ : SphereMap) : Prop where
  ded : ∀ r : ℝ, 0 < r → (fp (sd Φ) φ r ∈ ded Φ y ↔ w.val r ≤ 0)
  ord : ∀ u m z σ r r₀, Live Φ w φ x y u m z → z.μ = .launch → Stroke Φ z σ → 0 ≤ r → fp (sd Φ) φ r = m.finish → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ = σ.finish → r < r₀

/-- What holds for almost every walk with a departure. -/
structure Nice (Φ : Strand A) (w : Wall) (φ : SphereMap) (r : Rule Ref) (F : Set (Ref × Curve)) (v : View) (x y : Curve) (n : ℕ) (B : ℝ) (c : Curve) : Prop where
  at_ : At Φ w φ r F v x y n B c
  simple : c.Simple
  box : Boxed Φ.i Φ.a Φ.u → Goes Φ c (Curve.const (Φ.front c).1.finish)
  free : ¬Boxed Φ.i Φ.a Φ.u → ∀ r₀ r₁, 0 ≤ r₀ → fp (sd Φ) φ r₀ ∈ Φ.W Φ.a →
    (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ → Goes Φ c (leg (sd Φ) φ r₀ r₁)
  aft : ∀ m z σ r₀ r₁, Live Φ w φ x y (Φ.front c) m z → Stroke Φ z σ → Goes Φ c (m.join σ) → σ.finish ∉ Φ.V Φ.b →
    0 ≤ r₀ → fp (sd Φ) φ r₀ = σ.finish → Stop Φ w φ r₀ r₁ → Goes Φ c ((m.join σ).join (leg (sd Φ) φ r₀ r₁))
  fine : ∀ m z σ, Live Φ w φ x y (Φ.front c) m z → Cut Φ x y (Φ.front c) m σ → Goes Φ c (m.join σ) → Stroke Φ z σ
  prog : Φ.Mid y c → ∀ m z, Live Φ w φ x y (Φ.front c) m z → m.Prefix (Φ.arc c) → ∃ σ, Cut Φ x y (Φ.front c) m σ ∧ (m.join σ).Prefix (Φ.arc c)
  keep : Φ.Mid y c → ∀ m r₀ r₁, m.Prefix (Φ.arc c) → m.finish = fp (sd Φ) φ r₁ → 0 ≤ r₀ → Stop Φ w φ r₀ r₁ →
    fp (sd Φ) φ r₁ ∉ Φ.V Φ.b → (¬Boxed Φ.i Φ.a Φ.u ∧ fp (sd Φ) φ r₀ ∈ Φ.W Φ.a ∨ fp (sd Φ) φ r₀ ∈ ded Φ y ∧ fp (sd Φ) φ r₀ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) →
    Far Φ y (Φ.front c) m

/-- The first path. -/
theorem Nice.ini (N : Nice Φ w φ r F v x y n B c) : Goes Φ c (r.ini (see (v, Φ.front c))) := by
  by_cases hb : Boxed Φ.i Φ.a Φ.u
  · rw [N.at_.one.box hb]; exact N.box hb
  · obtain ⟨r₀, h0, hW, hf, hu⟩ := N.at_.good.start.free hb
    obtain ⟨r₁, h1, e⟩ := N.at_.good.free hb r₀ h0 hW hf
    rw [e]; exact N.free hb r₀ r₁ h0 hW hf h1

/-- With one more stroke. -/
theorem Nice.fwd (T : N11_4Sch.Site Φ Dm) (N : Nice Φ w φ r F v x y n B c) (h : Hist Φ r (v, Φ.front c) j m) (hl : (see (v, Φ.front c), m) ∈ r.Lv) {z : Pt}
    (hz : Live Φ w φ x y (Φ.front c) m z) (hs : Stroke Φ z σ) (hg : Goes Φ c (m.join σ)) :
    Goes Φ c (r.nx ((see (v, Φ.front c), m), σ)) ∧ Hist Φ r (v, Φ.front c) (j + 1) (r.nx ((see (v, Φ.front c), m), σ)) := by
  have O := N.at_.one
  have g := N.at_.good
  have hc := stroke_cut' T O.spot.bd.bed hz hs
  obtain ⟨h2, h3⟩ := (g.live j m h).1 hl
  refine ⟨?_, O.succ h h2 h3 hc⟩
  obtain ⟨-, e⟩ | ⟨h4, -, -, r₀, r₁, h0, e0, hst, e⟩ := O.after g hc
  · rw [e]; exact hg
  · rw [e]; exact N.aft m z σ r₀ r₁ hz hs hg h4 h0.le e0 hst

/-- Every path after `j + 1` strokes comes from one after `j` strokes. -/
theorem Nice.bwd (N : Nice Φ w φ r F v x y n B c) (h : Hist Φ r (v, Φ.front c) (j + 1) m') (hg : Goes Φ c m') :
    ∃ m σ, Hist Φ r (v, Φ.front c) j m ∧ (see (v, Φ.front c), m) ∈ r.Lv ∧ Goes Φ c m ∧ Goes Φ c (m.join σ) ∧
      (∀ z, Live Φ w φ x y (Φ.front c) m z → Stroke Φ z σ) ∧ m' = r.nx ((see (v, Φ.front c), m), σ) := by
  obtain ⟨m, σ, h1, h2, h3, h4, rfl⟩ := N.at_.one.hist_succ h
  obtain ⟨g1, g2⟩ := N.at_.back h1 h4 hg
  exact ⟨m, σ, h1, (N.at_.good.live j m h1).2 ⟨h2, h3⟩, g2, g1, fun z hz => N.fine m z σ hz h4 g1, rfl⟩

/-- **At the end of a way along the flank** the walk is at the end of the arc, or it draws on. -/
theorem Nice.land (N : Nice Φ w φ r F v x y n B c) (hM : Φ.Mid y c) (h : Hist Φ r (v, Φ.front c) j m) (hg : Goes Φ c m) {r₀ r₁ : ℝ}
    (hf : m.finish = fp (sd Φ) φ r₁) (hV : m.trace ∩ Φ.V Φ.b ⊆ {m.finish}) (h0 : 0 ≤ r₀) (hs : Stop Φ w φ r₀ r₁)
    (hr : ¬Boxed Φ.i Φ.a Φ.u ∧ fp (sd Φ) φ r₀ ∈ Φ.W Φ.a ∨ fp (sd Φ) φ r₀ ∈ ded Φ y ∧ fp (sd Φ) φ r₀ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) :
    (m = Φ.arc c ∧ (see (v, Φ.front c), m) ∈ F) ∨ (m.Prefix (Φ.arc c) ∧ (see (v, Φ.front c), m) ∈ r.Lv ∧ 0 < w.val r₁) := by
  have G := N.at_.one.geo
  obtain ⟨p1, p2⟩ := pre_arc G N.simple hM (N.at_.link h) hg hV
  by_cases h1 : fp (sd Φ) φ r₁ ∈ Φ.V Φ.b
  · have e := p2 (hf ▸ h1)
    exact Or.inl ⟨e, (N.at_.good.arcs j m h).2 (e ▸ over_arc G N.simple hM)⟩
  · exact Or.inr ⟨p1, (N.at_.good.live j m h).2 ⟨hf ▸ h1, Or.inr (N.keep hM m r₀ r₁ p1 hf h0 hs h1 hr)⟩, hs.mem.resolve_right h1⟩

/-- A way along the flank meets the gate of the other box only at its end. -/
theorem leg_meet (O : One Φ w φ r F v x y n B) {r₀ r₁ : ℝ} (hs : Stop Φ w φ r₀ r₁) : (leg (sd Φ) φ r₀ r₁).trace ∩ Φ.V Φ.b ⊆ {fp (sd Φ) φ r₁} := by
  rw [(O.legs r₀ r₁).2.2 hs.le]
  rintro _ ⟨⟨q, hq, rfl⟩, h⟩
  rcases hq.2.eq_or_lt with e | e
  · rw [e]; rfl
  · exact absurd h (hs.first q hq.1 e).2

/-- **The arc of a walk of `Mid`** is a path of the rule after at most `n + 1` strokes. -/
theorem Nice.arc (T : N11_4Sch.Site Φ Dm) (K : Env1 Φ x y w φ) (N : Nice Φ w φ r F v x y n B c) (hM : Φ.Mid y c)
    (hl : ∀ j m, Hist Φ r (v, Φ.front c) j m → Goes Φ c m → (see (v, Φ.front c), m) ∈ r.Lv → ∃ z, Live Φ w φ x y (Φ.front c) m z) :
    ∃ j ≤ n + 1, Hist Φ r (v, Φ.front c) j (Φ.arc c) ∧ (see (v, Φ.front c), Φ.arc c) ∈ F := by
  have O := N.at_.one
  have G := O.geo
  have g := N.at_.good
  set u := Φ.front c
  have key : ∀ j : ℕ, (∃ i ≤ j, Hist Φ r (v, u) i (Φ.arc c) ∧ (see (v, u), Φ.arc c) ∈ F) ∨
      ∃ m, Hist Φ r (v, u) j m ∧ m.Prefix (Φ.arc c) ∧ Goes Φ c m ∧ (see (v, u), m) ∈ r.Lv ∧ ((j = 0 ∧ Boxed Φ.i Φ.a Φ.u) ∨
        (¬(Boxed Φ.i Φ.a Φ.u ∧ m = Curve.const u.1.finish) ∧ ∃ r : ℝ, 0 ≤ r ∧ fp (sd Φ) φ r = m.finish ∧ 0 < w.val r ∧ j ≤ nmk w r)) := by
    intro j
    induction j with
    | zero =>
      have h0 : Hist Φ r (v, u) 0 (r.ini (see (v, u))) := .zero
      by_cases hb : Boxed Φ.i Φ.a Φ.u
      · refine Or.inr ⟨_, h0, ?_, N.ini, ?_, Or.inl ⟨rfl, hb⟩⟩
        · rw [O.box hb, show ((v, u) : Env).2.1.finish = (Φ.arc c).start from (front_path G c).2.trans (arc_start c)]
          exact const_pre _
        · refine (g.live 0 _ h0).2 ⟨?_, ?_⟩
          · rw [O.box hb, const_finish]
            show u.1.finish ∉ _
            rw [(front_path G c).2]
            exact disjoint_left.1 (WV_dj G) hM.dep.hit
          · rw [O.box hb]; exact Or.inl ⟨hb, rfl⟩
      · obtain ⟨r₀, h1, hW, hf, hu⟩ := g.start.free hb
        obtain ⟨r₁, h2, e⟩ := g.free hb r₀ h1 hW hf
        have hf' : (r.ini (see (v, u))).finish = fp (sd Φ) φ r₁ := by rw [e]; exact (O.legs r₀ r₁).2.1
        rcases N.land hM h0 N.ini hf' (by rw [hf', e]; exact leg_meet O h2) h1 h2 (Or.inl ⟨hb, hW⟩) with ⟨e1, h3⟩ | ⟨h3, h4, h5⟩
        · exact Or.inl ⟨0, le_rfl, e1 ▸ h0, e1 ▸ h3⟩
        · exact Or.inr ⟨_, h0, h3, N.ini, h4, Or.inr ⟨fun h => hb h.1, r₁, h1.trans h2.le, hf'.symm, h5, Nat.zero_le _⟩⟩
    | succ j ih =>
      rcases ih with ⟨i, hi, h⟩ | ⟨m, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨i, hi.trans (Nat.le_succ j), h⟩
      obtain ⟨z, hz⟩ := hl j m h1 h3 h4
      obtain ⟨σ, hc, hp⟩ := N.prog hM m z hz h2
      have ejs : (Φ.path c).finish = (m.join σ).start := (N.at_.link h1).trans (join_start hc.start.symm).symm
      have hg := goes_pre G ejs hp (goes_arc G c)
      have hs := N.fine m z σ hz hc hg
      obtain ⟨k1, k2⟩ := N.fwd T h1 h4 hz hs hg
      have ef : (m.join σ).finish = σ.finish := join_finish hc.start.symm
      obtain ⟨hV, e⟩ | ⟨hV, hd, hw, r₀, r₁, h0, e0, hst, e⟩ := O.after g hc
      · have e1 : m.join σ = Φ.arc c := pre_last hM.simple hp (arc_meet G c ⟨pre_sub hp (finish_mem _), by rw [ef]; exact hV⟩)
        have e2 := e.trans e1
        exact Or.inl ⟨j + 1, le_rfl, e2 ▸ k2, e2 ▸ (g.arcs _ _ k2).2 (e2 ▸ over_arc G N.simple hM)⟩
      · have l := O.legs r₀ r₁
        have ej : (m.join σ).finish = (leg (sd Φ) φ r₀ r₁).start := ef.trans (e0.symm.trans l.1.symm)
        have hf : (r.nx ((see (v, u), m), σ)).finish = fp (sd Φ) φ r₁ := by rw [e, join_finish ej, l.2.1]
        have hv : (r.nx ((see (v, u), m), σ)).trace ∩ Φ.V Φ.b ⊆ {(r.nx ((see (v, u), m), σ)).finish} := by
          rw [hf, e, trace_join ej]
          rintro q ⟨h6 | h6, h7⟩
          · have h8 := arc_meet G c ⟨pre_sub hp h6, h7⟩
            have h9 : m.join σ = Φ.arc c := pre_end hM.simple hp ((show q = _ from h8) ▸ h6)
            exact absurd hM.hit (by rw [← h9, ef]; exact hV)
          · exact leg_meet O hst ⟨h6, h7⟩
        have v0 : w.val r₀ ≤ 0 := (K.ded r₀ h0).1 (e0 ▸ hd)
        rcases N.land hM k2 k1 hf hv h0.le hst (Or.inr ⟨e0 ▸ hd, e0 ▸ hw⟩) with ⟨e1, h6⟩ | ⟨h6, h7, h8⟩
        · exact Or.inl ⟨j + 1, le_rfl, e1 ▸ k2, e1 ▸ h6⟩
        · have c1 : nmk w r₀ < nmk w r₁ := mk_lt w hst.le (v0.trans_lt h8).ne
          refine Or.inr ⟨_, k2, h6, k1, h7, Or.inr ⟨fun h9 => ?_, r₁, h0.le.trans hst.le, hf.symm, h8, ?_⟩⟩
          · have h10 := (simple_nt hc.simple).mono (show σ.trace ⊆ (r.nx ((see (v, u), m), σ)).trace by
              rw [e, trace_join ej, trace_join hc.start.symm]; exact subset_union_right.trans subset_union_left)
            rw [h9.2, DefectA06.trace_const] at h10
            exact not_nontrivial_singleton h10
          · rcases h5 with ⟨h9, -⟩ | ⟨h9, q, q0, e2, vq, h10⟩
            · omega
            · have hμ : z.μ = .launch := by
                rcases hz.mode with ⟨-, a1, a2, -⟩ | ⟨a1, -⟩
                · exact absurd ⟨a1, a2⟩ h9
                · exact a1
              have lt := K.ord u m z σ q r₀ hz hμ hs q0 e2 h0.le e0
              have c2 : nmk w q < nmk w r₀ := mk_lt w lt.le (v0.trans_lt vq).ne'
              omega
  rcases key (n + 1) with h | ⟨m, -, -, -, -, ⟨h, -⟩ | ⟨-, q, -, -, -, h⟩⟩
  · exact h
  · exact absurd h (Nat.succ_ne_zero n)
  · have := (h.trans (mk_le w q)).trans O.spot.bd.bdd.1
    omega

/-- **Conversely** a walk along a path of `F` is in `Mid`, and the path is its arc. -/
theorem At.arc (a : At Φ w φ r F v x y n B c) (h : Hist Φ r (v, Φ.front c) j m) (hg : Goes Φ c m) (hF : (see (v, Φ.front c), m) ∈ F) :
    Φ.Mid y c ∧ Φ.arc c = m := by
  obtain ⟨-, h1, -, h3⟩ := (a.good.arcs j m h).1 hF
  obtain ⟨k1, k2, -⟩ := mid_ext a.one.geo hg h1
  exact ⟨k1, k2.trans h3⟩

end IGBlueprint.Lib.N11_4Shb
