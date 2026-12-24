import IGBlueprint.Lib.N11_4SheWrd
import IGBlueprint.Lib.N11_4ShePth
import IGBlueprint.Lib.N8_2FinNid

/-! # Node 11.4, the middle of a walk: `IdleStep`

A walk which only follows the flank. Its fictitious chord begins at a point `ρ` of the flank between the two gates, at the level `0`; its chart is the chart of the lane,
moved by `ρ`, its domain the lane. The word is read from the wall outside of a small interval around `ρ`; in this interval, which no window sees, it is chosen
such that the chord can start. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4She
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Way Around Readings wal rdg wnd core Over)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before oth)
open IGBlueprint.Lib.N12_2Fin (tip tip_near)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B Dm : ℝ}

theorem fp_inj (hφ : InjOn φ (closure half)) (t : Side) : Function.Injective (fp t φ) := fun a b h => by
  have h1 := N7_3Fin.realPt_inj (hφ (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h)
  rw [← N11_4Sqa.sg_back t a, h1, N11_4Sqa.sg_back]

theorem opp_sign (t : Side) : t.opp.sign = -t.sign := by cases t <;> simp [Side.sign, Side.opp]

theorem side_or (t t' : Side) : t' = t ∨ t' = t.opp := by cases t <;> cases t' <;> simp [Side.opp]

/-- The points of the flank and of the middle, by their parameter. -/
structure Line (Φ : Strand A) (x y : Curve) (g : ℝ → Sph) : Prop where
  inj : Function.Injective g
  zero : g 0 = Φ.a.turn (pt 0)
  up : ∀ r, 0 ≤ r → g r ∈ wal Φ y
  down : ∀ r, r < 0 → g r ∈ x.openTrace
  apart : Disjoint (wal Φ y) x.openTrace

theorem wal_flk (Φ : Strand A) (x y : Curve) : wal Φ y = (flk Φ x y Φ.s).trace := by
  unfold wal flk; rw [ite_eq_left rfl, ite_eq_left rfl]

theorem line_of (hx : Middle x) (hy : Before Φ y) (D : BedOf Φ x y w φ) : Line Φ x y (fp (sd Φ) φ) := by
  have La := lane_i hx hy D
  refine ⟨fp_inj D.cht.inj _, ?_, fun r hr => wal_mem hx D hr, fun r hr => ?_, by rw [wal_flk Φ x]; exact La.apart⟩
  · show φ (realPt (_ * 0)) = _
    rw [mul_zero, N7_3Fin.realPt_zero]; exact D.zero
  · rw [← La.bank_mid]
    refine mem_image_of_mem φ ⟨_, ?_, rfl⟩
    show 0 < (sd Φ).opp.sign * ((sd Φ).sign * r)
    rw [opp_sign, neg_mul, N11_4Sqa.sg_back]; linarith

/-- The chart moved to `ρ`. -/
def mv (t : Side) (φ : SphereMap) (ρ : ℝ) : SphereMap := φ ∘ translate ((t.sign * ρ : ℝ) : ℂ)

theorem mv_real (t : Side) (φ : SphereMap) (ρ s : ℝ) : mv t φ ρ (realPt (t.sign * s)) = fp t φ (ρ + s) := by
  show φ (translate _ (realPt _)) = φ (realPt _)
  rw [N7_3Fin.translate_realPt]
  congr 2; ring

theorem mv_image (t : Side) (φ : SphereMap) (ρ : ℝ) : mv t φ ρ '' half = φ '' half := by
  have key : ∀ a : ℝ, translate (a : ℂ) '' half ⊆ half := fun a => (N8_2Fin.emb_translate a).up.image_subset
  unfold mv
  rw [image_comp]
  refine congrArg (φ '' ·) (Subset.antisymm (key _) fun p hp => ⟨translate ((-(t.sign * ρ) : ℝ) : ℂ) p, key _ ⟨p, hp, rfl⟩, ?_⟩)
  obtain ⟨z, -, rfl⟩ := hp
  show pt (z + ((-(t.sign * ρ) : ℝ) : ℂ) + ((t.sign * ρ : ℝ) : ℂ)) = pt z
  congr 1; push_cast; ring

/-- **`IdleStep`.** -/
theorem idleStep (i : Bool) (k : ℝ) (p : Profile) : IdleStep i k p := by
  intro n B _ hp _
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(n + 2, 2 * B + 2 + |avoid k|), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ hS hba x y w φ r₀ r₁ hx hy hyd D h0 hW hf hst u ho
  have G := hS.geo
  have L0 : 0 < Φ.L := G.pos
  have hD : 0 < Φ.D := by have : 40 * Φ.L < Φ.D := hS.big; linarith
  have hx' : Middle x := hx.1
  have La := lane_i hx' hy D.bed
  have LV := lane_of hx' D.bed
  have hφ := LV.chart.2
  have T := line_of hx' hy D.bed
  set t := sd Φ with ht
  set g := fp t φ with hg
  have gc : Continuous g := fp_cont hφ t
  obtain ⟨o1, o2, o3, o4⟩ := ho
  obtain ⟨m1, m2, m3⟩ := leg_facts t hφ r₀ r₁
  -- the point between
  have hV : g r₁ ∈ Φ.V Φ.b := by have := o2.hit; rwa [o4, m2] at this
  have eb : Φ.b = oth Φ.a := (N11_4Sdj.oth_A Φ.i).symm
  obtain ⟨ρ, h1, h2, hρ⟩ := exists_mid gc hst.le (e := Φ.a) ((gates_low G _).2 hW) (eb ▸ (gates_low G _).1 hV)
  have ρ0 : 0 < ρ := h0.trans_lt h1
  have hbb : ¬Boxed Φ.i Φ.b Φ.u := not_boxed hp G hS.base₁ hS.ok hx hy D.bed (ρ0.trans h2) hV
  obtain ⟨c, c0, hc⟩ := windows G hD
  obtain ⟨δ', hδ', hn⟩ := Metric.eventually_nhds_iff.1 (around_mid gc c0 hρ)
  obtain ⟨δ, δ0, hδ⟩ := exists_between (lt_min hδ' ρ0)
  have δρ : δ < ρ := hδ.trans_le (min_le_right _ _)
  have far : ∀ q, |q| ≤ δ → ∀ e : End, g (ρ + q) ∉ e.near c := fun q hq => hn (by
    rw [Real.dist_eq, add_sub_cancel_left]; exact hq.trans_lt (hδ.trans_le (min_le_left _ _)))
  obtain ⟨d, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := exists_word D.bed.valid D.bdd k t δ0 δρ
  -- the path
  obtain ⟨p1, p2, p3, p4⟩ := way_facts G hφ T.inj h0 h1 h2 hW hf
  have so := opp_sign t
  have f0 : mv t φ ρ (pt 0) = g ρ := by
    have := mv_real t φ ρ 0
    rwa [mul_zero, N7_3Fin.realPt_zero, add_zero] at this
  have fpole : mv t φ ρ pole = φ pole := rfl
  have fv : ∀ v : ℝ, mv t φ ρ (realPt v) = g (ρ + t.sign * v) := fun v => by
    have := mv_real t φ ρ (t.sign * v)
    rwa [N11_4Sqa.sg_back] at this
  let z : Pt := ⟨x, y, .idle, u, leg t φ r₀ r₁, ⟨d, mv t φ ρ⟩⟩
  have zP : z.P.trace = g '' Icc 0 ρ := by
    show ((way u (leg t φ r₀ r₁)).through {mv t φ ρ (pt 0)}).trace = _
    rw [f0]; exact p3
  have wP : z.P.trace ⊆ wal Φ y := by rw [zP]; rintro _ ⟨q, hq, rfl⟩; exact T.up q hq.1
  have eR : z.d.region = φ '' half := mv_image t φ ρ
  have mem : ∀ q, g q ∈ wal Φ y → 0 ≤ q := fun q h => by
    by_contra hn
    exact disjoint_left.1 T.apart h (T.down q (not_le.1 hn))
  have memP : ∀ q, g q ∈ z.P.trace → 0 ≤ q ∧ q ≤ ρ := fun q h => by
    rw [zP] at h
    obtain ⟨q', h3, e⟩ := h
    exact T.inj e ▸ h3
  have Zc : ∀ q ∈ Φ.a.near (Φ.D / 2) ∪ Φ.b.near (Φ.D / 2), ∃ e : End, q ∈ e.near c := fun q hq =>
    hq.elim (fun h => ⟨_, (hc _).2 h⟩) fun h => ⟨_, (hc _).2 h⟩
  have cb : core Φ Φ.b = wnd Φ Φ.b := by unfold core wnd; rw [ite_eq_right hbb]
  have posv : ∀ (t' : Side) (v : ℝ), v ∈ t'.ray → t' = t ∧ 0 < t.sign * v ∧ |v| = t.sign * v ∨ t' = t.opp ∧ t.sign * v < 0 ∧ |v| = -(t.sign * v) := fun t' v hv => by
    have hv' : 0 < t'.sign * v := hv
    rcases side_or t t' with rfl | rfl
    · exact Or.inl ⟨rfl, hv', N11_4Sqa.abs_sg hv'.le⟩
    · have h3 := N11_4Sqa.abs_sg hv'.le
      rw [so] at hv' h3
      exact Or.inr ⟨rfl, by linarith, by linarith⟩
  have big : ∀ q, (∃ e : End, g (ρ + q) ∈ e.near c) → δ < |q| := fun q ⟨e, h⟩ => by
    by_contra hn
    exact far q (not_lt.1 hn) e h
  -- no mark at the place
  have nomark : ∀ v : ℝ, v ∉ d.marks → ∀ j, ρ + t.sign * v ≠ w.pos j := fun v hv j e => hv (by
    have := d6 j
    rwa [← e, add_sub_cancel_left, N11_4Sqa.sg_back] at this)
  have tr0 : ∀ q, 0 ≤ q → g q ∈ closure (φ '' half) := fun q _ => hφ.image_closure ⟨_, N7_3Fin.realPt_mem _, rfl⟩
  have E := N11_4.extended_emb LV.chart LV.sub (N8_2Fin.emb_translate (t.sign * ρ))
  have sof : N11_4Sdm.Sofar Φ y u (leg t φ r₀ r₁) := ⟨fun h => absurd h hba, fun _ => by have := o2.free₀ hba; rwa [o4] at this⟩
  have lm : g ρ ∈ (leg t φ r₀ r₁).trace := by rw [m3 hst.le]; exact ⟨ρ, ⟨h1.le, h2.le⟩, rfl⟩
  have off : g ρ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b := by
    have := far 0 (by rw [abs_zero]; exact δ0.le)
    rw [add_zero] at this
    rintro (h | h)
    exacts [this _ ((hc _).1 h), this _ ((hc _).1 h)]
  refine ⟨z, ?_, rfl, rfl, rfl, rfl, rfl⟩
  refine
    { around := ⟨hx, hyd, hy⟩
      way := ⟨o1, p2.trans T.zero, ?_, o2.dep, o3⟩
      lane := ⟨φ, φ '' half, La, ?_, eR.subset⟩
      good := ⟨d1, ?_, ?_⟩
      bounded := fun s => ⟨d2 s, d3 s⟩
      goal := fpole.trans LV.goal
      region := ?_
      banks := ?_
      readings := ?_
      clean := ?_
      link := m1.trans p4.symm
      thin := fun h => absurd h hba
      fresh := fun h => by cases h
      launch := fun h => by cases h
      idle := fun _ => ⟨hba, hbb, ?_, by show (leg t φ r₀ r₁).finish ∈ _; rw [m2]; exact hV, ?_, ?_, sof⟩ }
  · show Disjoint (way u (leg t φ r₀ r₁)).trace x.openTrace
    rw [p1]
    refine T.apart.mono_left ?_
    rintro _ ⟨q, hq, rfl⟩; exact T.up q hq.1
  · show (way u (leg t φ r₀ r₁)).trace ⊆ _
    rw [p1]
    rintro _ ⟨q, hq, rfl⟩; exact tr0 q hq.1
  · exact E.1
  · rw [eR]; exact LV.sub
  · rw [eR]
    have e1 : (⋃ t', (flk Φ x y t').trace) ∪ z.P.trace = ⋃ t', (flk Φ x y t').trace :=
      union_eq_left.2 (wP.trans (by rw [wal_flk Φ x]; exact subset_iUnion (fun t' => (flk Φ x y t').trace) Φ.s))
    show IsComp (half \ ((⋃ t', (flk Φ x y t').trace) ∪ z.P.trace)) _
    rw [e1]; exact LV.comp
  · intro t'
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    show mv t φ ρ (realPt v) ∈ (flk Φ x y (departSide Φ.a t')).trace ∪ z.P.trace
    rw [fv]
    have sde : departSide Φ.a t = Φ.s := La.side
    rcases posv t' v hv with ⟨rfl, h3, -⟩ | ⟨rfl, h3, -⟩
    · left; rw [sde, ← wal_flk Φ x]; exact T.up _ (by linarith)
    · rcases lt_or_ge (ρ + t.sign * v) 0 with h4 | h4
      · left
        have e2 : departSide Φ.a t.opp = Φ.s.opp := by
          rw [← sde]; unfold departSide; split_ifs <;> rfl
        rw [e2, N11_4Sdo.flk_opp Φ x y (N11_4Sdo.opp_ne _), N7_4.trace_eq_ends_union_openTrace]
        exact Or.inr (T.down _ h4)
      · right; rw [zP]; exact ⟨_, ⟨h4, by linarith⟩, rfl⟩
  · show Readings Φ (if N11_4Sdm.Mode.idle = N11_4Sdm.Mode.idle then _ else _) z
    rw [ite_eq_left rfl]
    refine ⟨fun t' v hv hZ hm => ?_, fun t' v hv hm hZ hw hP => ?_, fun t' v hv hZ hP hw => absurd (wP hP) hw, fun t' a b hab hZ v hv hm => ?_⟩
    · replace hm : mv t φ ρ (realPt v) ∈ x.openTrace := hm
      rw [fv] at hm
      have h4 : ρ + t.sign * v < 0 := by
        by_contra hn
        exact disjoint_left.1 T.apart (T.up _ (not_lt.1 hn)) hm
      rcases posv t' v hv with ⟨rfl, h3, -⟩ | ⟨rfl, h3, e⟩
      · linarith
      · show d.cum t.opp |v| = avoid k
        rw [e]; exact d9 _ (by linarith)
    · replace hw : mv t φ ρ (realPt v) ∈ wal Φ y := hw
      replace hP : mv t φ ρ (realPt v) ∉ z.P.trace := hP
      replace hZ : mv t φ ρ (realPt v) ∈ _ := hZ
      show d.cum t' |v| = rdg Φ (mv t φ ρ (realPt v))
      rw [fv] at hw hP hZ ⊢
      have h4 := mem _ hw
      have h5 : ρ < ρ + t.sign * v := by
        by_contra hn
        exact hP (by rw [zP]; exact ⟨_, ⟨h4, not_lt.1 hn⟩, rfl⟩)
      have h6 := big _ (Zc _ hZ)
      rcases posv t' v hv with ⟨rfl, h3, e⟩ | ⟨rfl, h3, e⟩
      · rw [abs_of_pos h3] at h6
        rw [e, d7 _ h6.le, D.read _ (by linarith) (nomark v hm)]; ring
      · linarith
    · obtain ⟨⟨hZ', hP⟩, hw⟩ := hZ v hv
      replace hP : mv t φ ρ (realPt v) ∈ z.P.trace := hP
      replace hZ' : mv t φ ρ (realPt v) ∈ _ := hZ'
      show d.cum t' |v| = -2 - rdg Φ (mv t φ ρ (realPt v))
      rw [fv] at hP hZ' ⊢
      have h4 := memP _ hP
      have h6 := big _ (Zc _ hZ')
      rcases posv t' v (hab hv) with ⟨rfl, h3, e⟩ | ⟨rfl, h3, e⟩
      · linarith
      · rw [abs_of_neg h3] at h6
        have h7 : ρ + t.sign * v ≠ 0 := fun h => hm (by
          have h8 : t.opp.sign * ρ = v := by
            rw [so, ← N11_4Sqa.sg_back t v, show t.sign * v = -ρ by linarith]; ring
          exact h8 ▸ d5)
        have h8 : 0 < ρ + t.sign * v := lt_of_le_of_ne h4.1 h7.symm
        have e3 : ρ - -(t.sign * v) = ρ + t.sign * v := by ring
        rw [e, d8 _ h6.le (by linarith) (by rw [e3]; exact nomark v hm), e3, D.read _ h8 (nomark v hm)]; ring
  · intro v hv v0
    show (mv t φ ρ (realPt v) ∈ wnd Φ Φ.a → mv t φ ρ (realPt v) = _ ∨ _) ∧ mv t φ ρ (realPt v) ∉ core Φ Φ.b
    rw [cb, fv]
    have near : |t.sign * v| ≤ δ → g (ρ + t.sign * v) ∉ wnd Φ Φ.a ∧ g (ρ + t.sign * v) ∉ wnd Φ Φ.b := fun h =>
      ⟨fun h' => far _ h _ ((hc _).1 h'), fun h' => far _ h _ ((hc _).1 h')⟩
    rcases d4 v hv v0 with rfl | rfl | rfl | ⟨j, rfl⟩
    · have := near (by rw [N11_4Sqa.sg_back, abs_of_pos δ0])
      exact ⟨fun h => absurd h this.1, this.2⟩
    · have := near (by rw [so, neg_mul, mul_neg, N11_4Sqa.sg_back, abs_neg, abs_of_pos δ0])
      exact ⟨fun h => absurd h this.1, this.2⟩
    · have e : ρ + t.sign * (t.opp.sign * ρ) = 0 := by rw [so, neg_mul, mul_neg, N11_4Sqa.sg_back, add_neg_cancel]
      rw [e, T.zero]
      refine ⟨fun _ => Or.inl rfl, ?_⟩
      have h3 := G.dj Φ.a
      rw [← eb] at h3
      rw [N11_4Sdj.turn_zero]
      exact disjoint_left.1 h3 (tip_near _ _)
    · have e : ρ + t.sign * (t.sign * (w.pos j - ρ)) = w.pos j := by rw [N11_4Sqa.sg_back]; ring
      rw [e]
      exact ⟨fun h => absurd h (marks_far hp L0 hS.ok hx' hy D hba j), marks_far hp L0 hS.ok hx' hy D hbb j⟩
  · show (leg t φ r₀ r₁).trace ⊆ wal Φ y
    exact leg_wal hx' D.bed h0 hst.le
  · show mv t φ ρ (pt 0) ∈ _
    rw [f0]; exact lm
  · show mv t φ ρ (pt 0) ∉ _
    rw [f0]; exact off

end IGBlueprint.Lib.N11_4She
