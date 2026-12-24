import IGBlueprint.Lib.N14_1FinTrcLfiSel
import IGBlueprint.Lib.N14_1FinTrcLfiCst

/-!
# Node 11.4 for models without returns: the completion of the left record

`old_wall`, `old_path`: the record and the old exterior part of a curve in the left test. **`lFill : LFill`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLfi
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint.Lib.N14_1FinTrcInn (Cross pic tm oth)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {n : ℕ} {a θ : ℝ} {G : End → EndBox} {U V : End → Region} {x : Curve}

/-- **The old exterior part** as a path, and the record does not reach the pole. -/
theorem old_path (hG : ∀ e, (G e).valid) (hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p) (hU : ∀ e, ∀ p ∈ U e, low n p)
    (hc : halfChord x) (hs : x.Simple) (hx : ∀ e, N14_1FinTrc.Pass (G e) (U e) (cen n e x)) (e : End) :
    (∃ f S, Pth (G e) (U e) (cen n e (reading n G x)) f S) ∧ pole ∉ (cen n e (reading n G x)).trace := by
  obtain ⟨S, T, ht⟩ := exists_times hG hA hU hc hx
  have c := N17_2Window.continuous_run x
  have pc : Continuous (pic n e x) := by rw [pic_eq]; exact picF_cont c
  have q := ht.cr e
  have o := ht.ord e
  have mS : S e ∈ I := ⟨q.S0, q.ST.trans q.T1⟩
  have mS' : 1 - S (oth e) ∈ I := ⟨by linarith [q.S0, q.ST], by linarith [ht.Spos (oth e)]⟩
  have inj : ∀ s ∈ I, ∀ t ∈ I, pic n e x s = pic n e x t → s = t := fun s hs' t ht' he => by
    rw [pic_eq] at he
    have h1 := congrArg (ofP n e) he
    unfold picF at h1
    rw [ofP_toP, ofP_toP] at h1
    have h2 := hs (tm_mem e hs') (tm_mem e ht') h1
    cases e
    · exact h2
    · simp only [tm] at h2; linarith
  have h0 := toP_ends n
  have p0 : pic n e x 0 = pt 0 ∧ pic n e x 1 = pole := by
    rw [pic_eq]
    cases e
    · exact ⟨(congrArg (toP n .bottom) hc.1).trans h0.1, (congrArg (toP n .bottom) hc.2.1).trans h0.2.1⟩
    · refine ⟨?_, ?_⟩
      · show toP n .top (x.run (1 - 0)) = _
        rw [sub_zero, show x.run 1 = pole from hc.2.1]; exact h0.2.2.2
      · show toP n .top (x.run (1 - 1)) = _
        rw [sub_self, show x.run 0 = pt 0 from hc.1]; exact h0.2.2.1
  have tr : (cen n e (reading n G x)).trace = pic n e x '' Icc (S e) (1 - S (oth e)) := by
    rw [ht.record hG e, seg_trace pc.continuousOn mS mS', uIcc_of_le (by linarith [q.ST])]
  have hP := hx e
  rw [N14_1FinTrcInn.cen_eq] at hP
  obtain ⟨-, -, x3, -, -⟩ := q.pieces (hG e) pc.continuousOn le_rfl q.S0 q.T1 le_rfl
  have hout := hP.out
  have hext := hP.ext.2
  rw [x3, seg_trace pc.continuousOn I0 mS, uIcc_of_le q.S0] at hout hext
  have hST : S e < T e := q.ST.lt_of_ne fun h => disjoint_left.1 (vw_disjoint (hG e)) q.v (h ▸ q.w)
  refine ⟨⟨pic n e x, S e, pc, ht.Spos e, p0.1, ?_, fun s hs' => ⟨hout ⟨s, hs', rfl⟩, ?_, q.w_off s ⟨hs'.1, hs'.2.trans_lt hST⟩,
    disjoint_left.1 hext ⟨s, hs', rfl⟩⟩, fun s hs' h => ?_⟩, fun h => ?_⟩
  · rw [ht.record hG e]; exact ((seg_ends pc.continuousOn mS mS').1).symm
  · rw [pic_eq]; exact toP_closure n e hc _ ⟨_, tm_mem e ⟨hs'.1, hs'.2.trans mS.2⟩, rfl⟩
  · rw [tr] at h
    obtain ⟨t, h1, h2⟩ := h
    have := inj t ⟨mS.1.trans h1.1, h1.2.trans mS'.2⟩ s ⟨hs'.1, hs'.2.le.trans mS.2⟩ h2
    linarith [h1.1, hs'.2]
  · rw [tr] at h
    obtain ⟨t, h1, h2⟩ := h
    have := inj t ⟨mS.1.trans h1.1, h1.2.trans mS'.2⟩ 1 I1 (h2.trans p0.2.symm)
    linarith [h1.2, ht.Spos (oth e)]

theorem mem_pic {r : Curve} {p : Sph} (hp : p ∈ r.trace) (e : End) : toP n e p ∈ (cen n e r).trace := by
  obtain ⟨t, ht, rfl⟩ := hp
  have c := N17_2Window.continuous_run r
  have e1 : cen n e r = seg (picF n e r.run) 0 1 := by
    conv_lhs => rw [seg_run r]
    exact cen_seg c e
  rw [e1, seg_trace (picF_cont c).continuousOn I0 I1, uIcc_of_le zero_le_one]
  refine ⟨tm e t, tm_mem e ht, ?_⟩
  unfold picF
  congr 2
  cases e <;> simp [tm]

/-- **Step 4.** The measurable completion of the left record. -/
theorem lFill : LFill := by
  intro a θ ha h0 h1 γ hγ G hG
  have hB : ∀ e, Bx a θ (G e) := fun e => ⟨ha, h0, h1, (hG e).valid, (hG e).low, (hG e).off⟩
  choose σ hσ hcst using fun e => consts (hB e) (hγ e) e
  refine ⟨min (σ .bottom) (σ .top), lt_min (hσ _) (hσ _), fun s _ hs => ?_⟩
  have hs' : ∀ e, s ≤ σ e := fun e => by
    cases e
    · exact hs.trans (min_le_left _ _)
    · exact hs.trans (min_le_right _ _)
  have hU := fun e => (hcst e s (hs' e)).1
  have hUl := fun e => (hcst e s (hs' e)).2.1
  have hV := fun e => (hcst e s (hs' e)).2.2
  choose sel smeas sgood using fun e => exists_sel (hB e) (hU e)
  refine ⟨⌈5 * a⌉₊, fun n hn => ⟨glued n fun r e => sel e (cen n e r), ?_, fun x hx hL => ?_⟩⟩
  · exact measurable_glued fun e => (smeas e).comp (measurable_cen n e)
  have hn : 5 * a ≤ n := Nat.ceil_le.1 hn
  have gv : ∀ e, (G e).valid := fun e => (hG e).valid
  have lown : ∀ {b : ℝ} {p : Sph}, b ≤ n → low b p → low n p := fun {b p} hb hp => by
    rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
    · exact Or.inl rfl
    · exact absurd hp (not_low_pole _)
    · rw [low_log] at hp ⊢; linarith
  have hA : ∀ e, ∀ p ∈ (G e).area, ¬ high n p := fun e p hp h2 => by
    have h3 : ¬ high (0 + a / 4) p := ((hG e).low hp).1
    rcases point_cases p with rfl | rfl | ⟨ζ, rfl⟩
    · exact not_high_zero _ h2
    · exact h3 (Or.inl rfl)
    · rw [high_log] at h2 h3; linarith
  have hUn : ∀ e, ∀ p ∈ lextS s a (turn e (γ e)) (G e), low n p := fun e p hp => lown hn (hUl e p hp)
  have hP : ∀ e, N14_1FinTrc.Pass (G e) (lextS s a (turn e (γ e)) (G e)) (cen n e x) := fun e => (hx e).1
  set r := reading n G x with hr
  have tip : ∀ e, Tip (G e) (cen n e r) := fun e =>
    tip_facts (U := fun e => lextS s a (turn e (γ e)) (G e)) gv hA hUn hL.chord hL.simple hP e
  have old := fun e => old_path (U := fun e => lextS s a (turn e (γ e)) (G e)) gv hA hUn hL.chord hL.simple hP e
  -- the points of the record
  have rcd : ∀ e, ∀ p ∈ (cen n e r).trace, ¬ low (-(33 * a / 32)) p ∧ (high (3 * a) p ∨ p ∈ Sec θ) := fun e p hp => by
    have area : p ∈ (G e).area → ¬ low (-(33 * a / 32)) p ∧ (high (3 * a) p ∨ p ∈ Sec θ) := fun h2 =>
      ⟨fun h3 => N14_1FinTrc.low_high (by linarith) h3 ((hB e).high h2), Or.inr ((hB e).sec h2)⟩
    rcases (tip e).rest p hp with h2 | ⟨z, hz, -, -, h2⟩ | ⟨h2, -⟩
    · obtain ⟨z, hz, -, -, h3⟩ := (tip e).start
      exact area ⟨z, hz, h3.symm.trans h2.symm⟩
    · exact area ⟨z, hz, h2.symm⟩
    · have h3 := hV e p ((hx e).2 h2)
      exact ⟨h3.1, h3.2 ((tip e).half hp)⟩
  have wall : ∀ e, Wall a (G e) (cen n e r) := fun e => ⟨tip e, fun p hp => (rcd e p hp).1, (old e).2⟩
  have good : ∀ e, Good a θ (G e) (lextS s a (turn e (γ e)) (G e)) (cen n e r) (sel e (cen n e r)) := fun e => by
    obtain ⟨f, S, hf⟩ := (old e).1
    exact sgood e _ f S (wall e) hf
  have d := complete (U := fun e => lextS s a (turn e (γ e)) (G e)) gv hA hUn hL.chord hL.simple hP fun e => (good e).ext
  have eq : glued n (fun r e => sel e (cen n e r)) r = comp n (fun e => sel e (cen n e r)) r := glued_eq fun e => (good e).ext.fin
  rw [eq]
  set y := comp n (fun e => sel e (cen n e r)) r with hy
  have same : reading n G y = r := d.same
  refine ⟨fun e => ⟨d.pass e, ?_⟩, ⟨⟨d.chord, d.simple, d.off _ hL.off⟩, ?_, ?_⟩, same⟩
  · rw [same]; exact (hx e).2
  · refine stubs_eq fun e => ?_
    obtain ⟨Z, z1, z2⟩ := d.first e
    rw [z2, N63_6Fin.join_through_out z1 (level_closed _) (good e).hit]
    exact (good e).stub
  · -- the sector
    intro ζ i0 i1 hre hm
    have key : ∀ e, ∀ ξ : ℂ, toP n e (logPoint ζ) = logPoint ξ → 0 ≤ ξ.im → ξ.im ≤ 3 * θ / 2 → ξ.re ≤ 3 * a → False := by
      intro e ξ e1 j0 j1 j2
      have ns := not_sec j0 j1
      rcases d.pts _ hm with h2 | ⟨e', h2⟩
      · have h3 := mem_pic (n := n) h2 e
        rw [e1] at h3
        rcases (rcd e _ h3).2 with h4 | h4
        · rw [high_log] at h4; linarith
        · exact ns h4
      · by_cases he : e' = e
        · subst he
          rw [e1] at h2
          rcases (good e').ang _ h2 with h3 | h3
          · exact log_ne.1 h3
          · exact ns h3
        · have he : e = oth e' := by
            cases e <;> cases e' <;> first | rfl | exact absurd rfl he
          have h3 := flip_high (n := n) (e := e') (hUl e' _ ((good e').ext.out h2))
          rw [ofP_toP, ← he, e1, high_log] at h3
          linarith
    rcases le_total 0 ζ.re with h2 | h2
    · rw [abs_of_nonneg h2] at hre
      exact key .top _ (toP_log n ζ).2 (by simpa using i0) (by simpa using i1) (by simp; linarith)
    · rw [abs_of_nonpos h2] at hre
      exact key .bottom _ (toP_log n ζ).1 (by simpa using i0) (by simpa using i1) (by simp; linarith)

end IGBlueprint.Lib.N14_1FinTrcLfi
