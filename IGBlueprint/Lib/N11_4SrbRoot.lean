import IGBlueprint.Lib.N11_4SrbBak

/-! # Node 11.4, the middle of a walk: `KeyStepA`, the arcs of the first end

`mid_key`, `twin_key`: read from the key of a state, the two arcs are the key of the record of the middle and of the record of the first walk.
`arcs_meas`: the arcs are Borel functions of the key. `keyStepA`: **`N11_4Sqg.KeyStepA`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sdj (oth dir fst₁ end_cases oth_A)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve}

/-! ### The numbers -/

theorem val_of (S : Sound Φ) (e : End) : (A e).valid Φ.p e Φ.L := by
  have key : ∀ (e : End) (J : Junction), Based Φ.p Φ.L A e J → (A e).valid Φ.p e Φ.L := fun e J B => by
    have h := B.ok.valid
    rwa [B.lab, B.prof, B.at_, B.len] at h
  rcases end_cases Φ.i e with h | h
  · exact key e Φ.J₀ (h ▸ S.b₀)
  · exact key e Φ.J₁ (h ▸ S.b₁)

theorem pos_of (S : Sound Φ) : 0 < Φ.L := S.b₀.len ▸ S.b₀.ok.pos

theorem geo_of (S : Sound Φ) : N11_4Sdj.Geo Φ := N11_4Sdc.geo_of (val_of S) S.b₀ S.b₁ (by linarith [pos_of S]) S.ok

theorem height_le (S : Sound Φ) (e : End) : 1000 * Φ.L ≤ Φ.C.height Φ.L Φ.D false e := by
  have h1 := S.ok.deep
  have h2 : 0 ≤ (Φ.C.x e : ℝ) * Φ.L := mul_nonneg (Nat.cast_nonneg _) (pos_of S).le
  show _ ≤ Φ.D + (Φ.C.x e : ℝ) * Φ.L
  linarith

theorem offs_ge (S : Sound Φ) : -Φ.L ≤ offs Φ.J₀ := by
  have L0 := pos_of S
  have h1 : ((max Φ.J₀.a Φ.J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le S.b₀.ok.small.1 S.b₀.ok.small.2.1
  have h2 : (0 : ℝ) ≤ (Φ.J₀.a : ℝ) := Nat.cast_nonneg _
  unfold offs
  rw [S.b₀.len]
  nlinarith

theorem deep_offs (S : Sound Φ) : Φ.J₀.deep Φ.D₀ + offs Φ.J₀ = Φ.C.height Φ.L Φ.D false Φ.a := by
  rw [S.ok.tied₀.height]
  show Φ.D₀ + ((max Φ.J₀.a Φ.J₀.b : ℕ) : ℝ) * Φ.J₀.L + (Φ.J₀.a * Φ.J₀.L - ((max Φ.J₀.a Φ.J₀.b : ℕ) : ℝ) * Φ.J₀.L) = _
  ring

theorem deep_ge (S : Sound Φ) : 20 * Φ.L ≤ Φ.J₀.deep Φ.D₀ := by
  have h := (geo_of S).deep Φ.a
  rw [show Φ.h Φ.a = Φ.J₀.deep Φ.D₀ from S.ok.tied₀.deep] at h
  linarith [pos_of S]

theorem near_eq (S : Sound Φ) (h : ℝ) (c : Curve) :
    Φ.J₀.nearArc h c = (Φ.a.outward (zoomEnd Φ.a h c)).through (extendedLevel Φ.a (-(20 * Φ.L))) := by
  unfold Junction.nearArc
  rw [S.b₀.at_, S.b₀.len]

/-! ### The arcs are read from the records -/

/-- The key of the middle after its last `v` is the key of its record. -/
theorem mid_key (S : Sound Φ) (hx : x ∈ Φ.mids false) :
    movedTo Φ.a (offs Φ.J₀) ((Φ.J₀.A.mid Φ.J₀.i).B.fromV (movedTo Φ.a (-offs Φ.J₀) (Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) x))) =
      Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (Φ.C.middle Φ.L Φ.D false x) := by
  have L0 := pos_of S
  have hv := val_of S
  have hs := hx.1.2.1
  have hh := hx.1.1
  have vb := (hv (oth Φ.a)).1 (Φ.C.i (oth Φ.a))
  obtain ⟨σ', T, h1, h2, h3, h4, h5, h6, h7⟩ := use_times vb L0 hs hh (hx.2 (oth Φ.a))
  have hl : Las (oth Φ.a) (Φ.C.mCut Φ.L Φ.D false (oth Φ.a)) (dir true (oth Φ.a) x.run) σ' :=
    use_las (by linarith [height_le S (oth Φ.a)]) h1 h2 h3 h6 h7
  have va := (hv Φ.a).1 (Φ.C.i Φ.a)
  have hf := hx.2 Φ.a
  rw [← deep_offs S] at hf
  have key := back_key va L0 hs hh hf (offs_ge S) (deep_ge S) (N11_4Sdp.mCut_closed hv)
    (show Φ.C.mCut Φ.L Φ.D false Φ.a = _ by rw [deep_offs S]; rfl) hl
  rw [N14_1.centralRecordRead_eq _ hs] at key
  rw [moved_eq, moved_eq, neg_neg, near_eq S, near_eq S, ← S.ok.tied₀.label]
  exact key

/-- The first walk is that of the state: its key after the last `v` is the key of its record. -/
theorem twin_key (S : Sound Φ) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) (ht : Twin Φ.i Φ.a Φ.u) :
    (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.fromV (Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) y) = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (Φ.seen y).1 := by
  have L0 := pos_of S
  have G := geo_of S
  have hs := hy.1
  have hh := hy.2.1
  have hu : 0 < Φ.a.wallValue (Φ.p.wall Φ.s) := ht.2
  have va := (val_of S Φ.a).2.1 (Φ.C.h Φ.a) Φ.s hu.ne'
  have hf := (hy.2.2.2 Φ.a hu).1
  have ed : Φ.C.shieldHeight Φ.L Φ.D Φ.a = Φ.J₀.deep Φ.D₀ := S.ok.tied₀.deep
  rw [ed, ← add_zero (Φ.J₀.deep Φ.D₀)] at hf
  obtain ⟨t, w, h1, h2, h3⟩ := N11_4Sdj.all_times G.first N11_4Sdj.first_before (N11_4Sdj.first_test hy)
  have E := (h1 (oth Φ.a)).at_
  have hl : Las (oth Φ.a) (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true (oth Φ.a)) (dir true (oth Φ.a) y.run) (t (oth Φ.a)) := by
    refine ⟨E.memθ, E.at_v, E.v_off, fun u hu => ?_⟩
    have k := E.near u ⟨hu.1, hu.2.trans E.le.2⟩
    refine N10_9Fin.near_mono ?_ k
    have := G.first.deep (oth Φ.a)
    have := G.first.pos
    linarith
  have key := back_key va L0 hs hh hf (by linarith) (deep_ge S) (fun e => G.first.V_closed e)
    (show Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true Φ.a = _ by
      rw [add_zero, ← ed]
      exact ite_eq_left hu) hl
  have z0 := zoom_zero Φ.a
  rw [neg_zero, z0, z0] at key
  have es : (Φ.seen y).1 = N14_1.centralRecordRead (Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) y := by
    unfold Strand.seen
    rw [ht.1]; rfl
  rw [near_eq S, near_eq S, ← S.ok.tied₀.edges, es]
  exact key

/-! ### Measurability -/

theorem zoom_meas (e : End) (h : ℝ) : Measurable (zoomEnd e h) := N14_1FinTst.measurable_moveHeight _

theorem arcX_meas (S : Sound Φ) : Measurable (arcX Φ) := by
  have hB : (Φ.J₀.A.mid Φ.J₀.i).B.valid := (S.b₀.ok.valid.1 Φ.J₀.i).1
  have h0 : Measurable fun κ : Key × Key => κ.1.1 Φ.s.opp := (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
  have e : arcX Φ = fun κ => zoomEnd Φ.a (-offs Φ.J₀) ((Φ.J₀.A.mid Φ.J₀.i).B.fromV (zoomEnd Φ.a (offs Φ.J₀) (κ.1.1 Φ.s.opp))) := by
    funext κ; unfold arcX; rw [moved_eq, moved_eq, neg_neg]
  rw [e]
  exact (zoom_meas _ _).comp ((N14_1FinTrc.measurable_fromV hB).comp ((zoom_meas _ _).comp h0))

theorem arcY_meas (S : Sound Φ) : Measurable (arcY Φ) := by
  unfold arcY
  by_cases hb : Boxed Φ.i Φ.a Φ.u
  · simp only [ite_eq_left hb]
    exact (zoom_meas _ _).comp (measurable_snd.comp measurable_fst)
  by_cases ht : Twin Φ.i Φ.a Φ.u
  · simp only [ite_eq_right hb, ite_eq_left ht]
    have hu : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [S.b₀.at_, S.b₀.prof]; exact ht.2.ne'
    exact (N14_1FinTrc.measurable_fromV (S.b₀.ok.valid.2.1 Φ.J₀.h Φ.s hu).1).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
  · simp only [ite_eq_right hb, ite_eq_right ht]
    exact measurable_const

/-! ### The step -/

/-- **A2 of `SetStepA`.** -/
theorem keyStepA : KeyStepA := by
  intro A Φ S
  refine ⟨fun j => ⟨?_, arcY_meas S⟩, fun N₀ B₀ z z' hz hz' he j _ _ _ => ?_⟩
  · by_cases hj : j = 0
    · have e : arc₁ Φ j = fun _ => rayArc Φ.J₀ Φ.s := by funext κ; exact ite_eq_left hj
      rw [e]; exact measurable_const
    · have e : arc₁ Φ j = arcX Φ := by funext κ; exact ite_eq_right hj
      rw [e]; exact arcX_meas S
  · have hr : see (z.env Φ) = see (z'.env Φ) := congrArg Prod.fst he
    have r1 : Φ.C.middle Φ.L Φ.D false z.x = Φ.C.middle Φ.L Φ.D false z'.x := congrArg (fun r : Ref => r.1.1) hr
    have r2 : (Φ.seen z.y).1 = (Φ.seen z'.y).1 := congrArg (fun r : Ref => r.1.2) hr
    have r3 : z.u.1 = z'.u.1 := congrArg (fun r : Ref => r.2) hr
    have no : Φ.s.opp ≠ Φ.s := by cases Φ.s <;> decide
    have fx : ∀ z : Pt, (key Φ z).1.1 Φ.s.opp = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) z.x := fun z => by
      show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s.opp) = _
      unfold flk; rw [ite_eq_right no]
    have hX : arcX Φ (key Φ z) = arcX Φ (key Φ z') := by
      unfold arcX
      rw [fx, fx, mid_key S hz.1.around.mid, mid_key S hz'.1.around.mid, r1]
    have hY : arcY Φ (key Φ z) = arcY Φ (key Φ z') := by
      unfold arcY
      by_cases hb : Boxed Φ.i Φ.a Φ.u
      · rw [ite_eq_left hb, ite_eq_left hb]
        exact congrArg (zoomEnd Φ.a (Φ.h Φ.a)) r3
      by_cases ht : Twin Φ.i Φ.a Φ.u
      · have fy : ∀ z : Pt, (key Φ z).1.1 Φ.s = Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) z.y := fun z => by
          show Φ.J₀.nearArc _ (flk Φ z.x z.y Φ.s) = _
          unfold flk; rw [ite_eq_left rfl, ht.1]; rfl
        rw [ite_eq_right hb, ite_eq_right hb, ite_eq_left ht, ite_eq_left ht, fy, fy, twin_key S (hz.1.around.first ht.1) ht,
          twin_key S (hz'.1.around.first ht.1) ht, r2]
      · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right ht, ite_eq_right ht]
    refine ⟨?_, hY⟩
    unfold arc₁
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]; exact hX

end IGBlueprint.Lib.N11_4Srb
