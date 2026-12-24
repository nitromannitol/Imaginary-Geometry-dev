import IGBlueprint.Lib.N78_MzhTxt
import IGBlueprint.Lib.N78_MvpFin
import IGBlueprint.Lib.N78_MyuJoi
import IGBlueprint.Lib.N78_MyuMea
import IGBlueprint.Lib.N78_MyxStp
import IGBlueprint.Lib.N78_MypTop

/-!
# Node 78.1, `WalkStep`, 2: the record is away from the inner points of a wall

`ae_inner`: the boundary line `X` is in the open half plane at times which are dense. `rec_free`: a real point `y ≠ 0` whose upper neighbourhood has no points of the record is not in the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzh
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myu

attribute [-instance] IGBlueprint.curveTopology

/-- The times in the open half plane are dense. -/
def Dense' (X : Curve) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, X.run t ∈ half

theorem inner_stage {w : Word} {a : Stage} (hR : N42_1Fin.Reg w a) (hl : 0 < a.life) : Dense' a.path := by
  obtain ⟨κ, R, hrun⟩ := N62_8Fin.stage_clock hR hl 0
  intro x y hx hxy hy
  obtain ⟨y', h1, h2⟩ := exists_between hxy
  have hα : x ∈ Ico (0 : ℝ) 1 := ⟨hx, hxy.trans_le hy⟩
  have hβ : y' ∈ Ico (0 : ℝ) 1 := ⟨hx.trans h1.le, h2.trans_le hy⟩
  obtain ⟨r, hr, hr'⟩ := N42_4Fin.strand_int hR (R.mono hα hβ h1) (R.lt _ hβ).le
  obtain ⟨ρ, hρ, rfl⟩ := R.surj r ((ENNReal.coe_lt_coe.2 hr.2).trans (R.lt _ hβ))
  exact ⟨ρ, ⟨(R.mono.lt_iff_lt hα hρ).1 hr.1, ((R.mono.lt_iff_lt hρ hβ).1 hr.2).trans h2⟩, by rw [hrun ρ hρ]; exact ⟨_, hr', rfl⟩⟩

/-- **The boundary line has no real piece.** -/
theorem ae_inner {p : PairParameters} (hp : p.good) (j : Bool) : ∀ᵐ h ∂(movingWord p j).field p.q, Dense' (lineAt p j h) := by
  filter_upwards [N78_Mvp.ae_stage hp.1 (N5_2.ready_of_legal (N78_Mpk.moving_legal hp j))] with h ⟨a, e, _, hR, hl⟩
  have h1 := inner_stage hR hl
  rw [e] at h1; exact h1

variable {y : ℝ} {T : Set ℂ}

/-- A curve which is at `y`, and near this time also in the open half plane, has points in the upper neighbourhood of `y`. -/
theorem curve_off {c : Curve} {A : Set ℝ} {t₀ : ℝ} (h0 : c.run t₀ = pt (y : ℂ)) (hcl : t₀ ∈ closure {t | t ∈ A ∧ c.run t ∈ half}) (hs : ∀ t ∈ A, ∀ z : ℂ, c.run t = pt z → z ∈ T)
    (hT : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∉ T) : False := by
  obtain ⟨W, hW, hyW, hW'⟩ := mem_nhdsWithin.1 hT
  have h1 : pt '' W ∈ 𝓝 (c.run t₀) := by
    rw [h0]; exact (OnePoint.isOpenEmbedding_coe.isOpenMap W hW).mem_nhds ⟨_, hyW, rfl⟩
  have h2 : ∀ᶠ t in 𝓝 t₀, c.run t ∈ pt '' W := (N17_2Window.continuous_run c).continuousAt.eventually h1
  obtain ⟨t, ⟨hA, z, hz, e⟩, w, hw, e'⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually h2).exists
  have : w = z := OnePoint.coe_injective (e'.trans e.symm)
  subst this
  exact hW' ⟨hw, hz⟩ (hs t hA w e.symm)

/-- A piece of the boundary line. -/
theorem piece_off {X : Curve} (hX : Dense' X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hs : ∀ z : ℂ, pt z ∈ X.run '' Icc a b → z ∈ T)
    (hT : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∉ T) : pt (y : ℂ) ∉ X.run '' Icc a b := by
  rintro ⟨t₀, ht, e⟩
  refine curve_off (A := Icc a b) e ?_ (fun t h z ez => hs z ⟨t, h, ez⟩) hT
  have h1 : Ioo a b ⊆ closure {t | t ∈ Icc a b ∧ X.run t ∈ half} := fun t h => by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨r, hr, hr'⟩ := hX t (min (t + ε) b) (ha.trans h.1.le) (lt_min (by linarith) h.2) ((min_le_right _ _).trans hb)
    refine ⟨r, h2 ?_, ⟨h.1.le.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩, hr'⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hr.1], hr.2.trans_le (min_le_left _ _)⟩
  have h2 := closure_minimal h1 isClosed_closure
  rw [closure_Ioo hab.ne] at h2
  exact h2 ht

theorem real_half : pt (y : ℂ) ∉ half := N78_Myp.real_off y

/-- A seed line. -/
theorem seed_off {z : ℂ} {L : Curve} (hL : Ln z L) (hs : ∀ w : ℂ, pt w ∈ L.trace → w ∈ T) (hT : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∉ T) : pt (y : ℂ) ∉ L.trace := by
  rintro ⟨t₀, ht, e⟩
  have h1 : t₀ = 1 := by
    by_contra hne
    exact real_half (e ▸ hL.half ht.1 (lt_of_le_of_ne ht.2 hne))
  subst h1
  refine curve_off (A := Ico 0 1) e ?_ (fun t h z ez => hs z ⟨t, ⟨h.1, h.2.le⟩, ez⟩) hT
  have h2 : {t | t ∈ Ico (0 : ℝ) 1 ∧ L.run t ∈ half} = Ico 0 1 := by
    ext t; exact ⟨fun h => h.1, fun h => ⟨h, hL.half h.1 h.2⟩⟩
  rw [h2, closure_Ico zero_ne_one]
  exact ⟨zero_le_one, le_rfl⟩

/-- **The record is away from the inner points of a wall.** -/
theorem rec_free {zm zh : ℂ} {k : Three} {X : Curve} {S : Stop} {E : Set Sph} (hX : X.Simple) (hX0 : X.run 0 = pt 0) (hX1 : X.run 1 = pole) (hD : Dense' X)
    (hL : Ln zm (Ray.limitPath hWin zm k.1)) (hLh : Ln zh (Ray.limitPath hWin zh k.2.2)) (hJ : N78_Myu.Joined X (Ray.limitPath hWin zm k.1))
    (hC : AgreeToBank (afterEnd X (Ray.limitPath hWin zm k.1)) k.2.1 (Ray.limitPath hWin zm k.1)) (hS : S.good) (ha : S.alive E X) (hE : threeTrace zm zh k ⊆ E) (hy : y ≠ 0)
    (hT : ∀ᶠ w in 𝓝[H] (y : ℂ), w ∉ recSet zm zh (N78_Myx.recOf zm zh k S X)) : (y : ℂ) ∉ recSet zm zh (N78_Myx.recOf zm zh k S X) := by
  have hy0 : pt (y : ℂ) ≠ pt 0 := fun e => hy (by exact_mod_cast OnePoint.coe_injective e)
  rintro (((h | h) | h) | h)
  · exact seed_off hL (fun w hw => .inl (.inl (.inl hw))) hT h
  · obtain ⟨t, t', h0, h1, h2, h3⟩ := hJ
    have e := joined_rest hX hX1 h0 h1 h2 h3 hC
    have h' : pt (y : ℂ) ∈ k.2.1.trace := h
    have e2 : k.2.1.trace = X.run '' Icc t' 1 := by rw [e, N47_3Fin.trace_part X (h0.trans h1).le h2 le_rfl]
    rw [e2] at h'
    rcases h2.lt_or_eq with h4 | h4
    · exact piece_off hD (h0.trans h1).le h4 le_rfl (fun z hz => .inl (.inl (.inr (show pt z ∈ k.2.1.trace from e2 ▸ hz)))) hT h'
    · rw [h4, Icc_self, image_singleton, mem_singleton_iff, hX1] at h'
      exact OnePoint.coe_ne_infty _ h'
  · exact seed_off hLh (fun w hw => .inl (.inr hw)) hT h
  · cases S with
    | none =>
      have h1 := N78_Myx.thru_sub _ _ h
      change pt (y : ℂ) ∈ (Curve.const (pt 0)).trace at h1
      rw [N78_Myx.const_tr] at h1
      exact hy0 h1
    | some S =>
      obtain ⟨b1, b2⟩ := N78_Myx.head_some ha hE
      have b3 : ((Stop.head (some S) X).through (threeTrace zm zh k)) = S.cut X := by rw [b1, b2]
      obtain ⟨u, hu, eu⟩ := (hS.1.2.2 X ha.1.1).1
      have b4 : ((Stop.head (some S) X).through (threeTrace zm zh k)).trace = X.run '' Icc 0 u := by rw [b3, ← eu, N47_3Fin.trace_part X le_rfl hu.1 hu.2]
      have h' : pt (y : ℂ) ∈ X.run '' Icc 0 u := b4 ▸ h
      rcases hu.1.lt_or_eq with h4 | h4
      · exact piece_off hD le_rfl h4 hu.2 (fun z hz => .inr (show pt z ∈ _ from b4 ▸ hz)) hT h'
      · rw [← h4, Icc_self, image_singleton, mem_singleton_iff, hX0] at h'
        exact hy0 h'

end IGBlueprint.Lib.N78_Mzh
