import IGBlueprint.S29Off
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N28_2SeenShift

/-!
# One measurable version of the off lines in the field and the height

In a proper domain the map of the fixed height serves. In the plane the field is known modulo `p.r` and the
lines read it modulo `2πχ`, so the laws of the readings differ from height to height. The map at the height
`v'` moves the field by a constant back into the section of `b.law`, and takes the line of one of the
countably many heights `k p.r`. Translation by a constant, followed by the return to the section, keeps the
law of the plane field, so each null set stays null.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2 IGBlueprint.Lib.N28_4Fin

variable {p : Seed}

/-- The field of the plane reads its test function of mass one in the period. -/
theorem plaw_unit (hp : p.good) : ∀ᵐ h ∂plaw p, h (unitTest ⊤) ∈ Ico 0 p.r := by
  have hr := seed_r_pos hp
  have h1 : plaw p = (wpField p.r).map ModField.rep := IGBlueprint.Lib.N28_3.plane_background_law hp
  rw [h1, ae_map_iff (measurable_rep hr).aemeasurable
    (measurableSet_preimage (LQGMetric.GFFInv.measurable_pair _) measurableSet_Ico)]
  refine ae_of_all _ fun y => ?_
  have h2 := rep_reduce hr y.rep
  rw [reduce_rep hr] at h2
  rw [h2]
  exact canon_mem hr _

theorem measurable_canon_shift (r a : ℝ) : Measurable fun h : PlaneField => canon r (shift h a) := by
  refine (measurable_canon r).comp (LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => ?_)
  simp only [shift_apply]
  exact (LQGMetric.GFFInv.measurable_pair φ).add_const _

/-- A constant added to the plane field, then the return to the section, keeps the law. -/
theorem plaw_turn (hp : p.good) (a : ℝ) : (plaw p).map (fun h => canon p.r (shift h a)) = plaw p := by
  have hr := seed_r_pos hp
  have h1 : plaw p = (wpField p.r).map ModField.rep := IGBlueprint.Lib.N28_3.plane_background_law hp
  have h2 : (fun h => canon p.r (shift h a)) ∘ ModField.rep =
      ModField.rep ∘ fun y : WPField p.r => nf p.r 0 a y.rep := by
    funext y
    have h3 : moveField ⊤ 0 a y.rep = shift y.rep a := by
      have h4 : ∀ w ∈ points (⊤ : Window), w + 0 ∈ points (⊤ : Window) := maps_top 0
      refine field_ext fun φ => ?_
      rw [IGBlueprint.Lib.N28_2Fin.moveField_apply h4, shift_apply]
      congr 2
      refine TestFunction.ext fun w => ?_
      show φ (w - 0) = φ w
      rw [sub_zero]
    show canon p.r (shift y.rep a) = (nf p.r 0 a y.rep).rep
    rw [nf, h3, rep_reduce hr]
  have hn : Measurable fun y : WPField p.r => nf p.r 0 a y.rep :=
    (measurable_nf _ _ _).comp (measurable_rep hr)
  rw [h1, Measure.map_map (measurable_canon_shift _ _) (measurable_rep hr), h2,
    ← Measure.map_map (measurable_rep hr) hn, map_nf hr]

/-- The height read by a line is a matter of the field: a constant moved from the field to the height,
and whole periods dropped, leave each reading as it was. -/
theorem read_turn (d : TravelDisk) (w : ℂ) (l : Sheet) (h : PlaneField) {a v v' : ℝ} {j : ℤ}
    (e : v + a + j * (Seed.flow p.q 0 0).r = v') :
    TravelDisk.read (U := ⊤) d p w v l (shift h a) = TravelDisk.read (U := ⊤) d p w v' l h := by
  have hm : ∀ z ∈ points (around d.collar w), z + w ∈ points d.collar :=
    IGBlueprint.Lib.N28_2Fin.around_maps
  have key : reduceField (Seed.flow p.q 0 0).r
        (moveField (around d.collar w) w v (l.field d.collar p (shift h a))) =
      reduceField (Seed.flow p.q 0 0).r
        (moveField (around d.collar w) w v' (l.field d.collar p h)) := by
    rw [IGBlueprint.Lib.N28_2.sheet_field_shift le_top]
    refine Quot.sound ⟨j, ?_⟩
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, IGBlueprint.Lib.N28_2Fin.moveField_apply hm,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hm, N25_2Pin.shift_apply]
    have hmass : mass (IGBlueprint.Lib.N28_2Fin.bk w hm φ) = mass φ :=
      IGBlueprint.Lib.N28_2Fin.mass_bk hm φ
    rw [hmass, ← e]
    ring
  unfold TravelDisk.read
  dsimp only
  rw [key]

/-- Countably many measurable maps, chosen by a measurable index. -/
theorem measurable_glue {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] (G : ι → α → β) (hG : ∀ n, Measurable (G n))
    (N : α → ι) (hN : Measurable N) : Measurable fun x => G (N x) x := by
  intro s hs
  have e : (fun x => G (N x) x) ⁻¹' s = ⋃ n, N ⁻¹' {n} ∩ G n ⁻¹' s := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (hN (measurableSet_singleton n)).inter (hG n hs)

theorem heights (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (h₀ : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U) :
    ∃ F : Fld b.U × ℝ → OffRay, Measurable F ∧
      ∀ v' : ℝ, (b.U = ⊤ ∨ v' = v) → OffGraph b p u v' (fun h => F (h, v')) := by
  have hO : ∀ w : ℝ, OffGraph b p u w (offGraph b p u w) := fun w =>
    (IGBlueprint.n29_12 b p u w hp hk hb h₀ hu).1
  rcases IGBlueprint.Lib.N25_1Fin.bg_cases hb with ⟨hU, -⟩ | ⟨-, rfl⟩
  · refine ⟨fun x => offGraph b p u v x.1, (hO v).1.comp measurable_fst, fun v' hv' => ?_⟩
    rcases hv' with hv' | rfl
    · exact absurd hv' hU
    · exact hO v'
  have hr := seed_r_pos hp
  generalize hs : (Seed.flow p.q 0 0).r = s
  -- the whole periods of `2πχ`, then the multiple of `p.r`
  let J : PlaneField × ℝ → ℤ := fun x => ⌊(x.1 (unitTest ⊤) + x.2) / s⌋
  let K : PlaneField × ℝ → ℤ := fun x => ⌊(x.1 (unitTest ⊤) + x.2 - J x * s) / p.r⌋
  let G : ℤ × ℤ → PlaneField × ℝ → OffRay := fun n x =>
    offGraph (.plane p.r) p u (n.2 * p.r) (shift x.1 (x.2 - n.2 * p.r - n.1 * s))
  have hc : Measurable fun x : PlaneField × ℝ => x.1 (unitTest ⊤) + x.2 :=
    ((LQGMetric.GFFInv.measurable_pair _).comp measurable_fst).add measurable_snd
  have hJ : Measurable J := (hc.div_const s).floor
  have hK : Measurable K :=
    ((hc.sub (((measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp hJ).mul_const s)).div_const
      p.r).floor
  have hG : ∀ n, Measurable (G n) := by
    intro n
    have h1 : Measurable fun x : PlaneField × ℝ => shift x.1 (x.2 - n.2 * p.r - n.1 * s) := by
      refine LQGMetric.GFFInv.measurable_distC_iff.2 fun φ => ?_
      simp only [shift_apply]
      exact ((LQGMetric.GFFInv.measurable_pair φ).comp measurable_fst).add
        (((measurable_snd.sub_const _).sub_const _).mul_const _)
    exact (hO _).1.comp h1
  have hF : Measurable fun x => G (J x, K x) x :=
    measurable_glue G hG (fun x => (J x, K x)) (hJ.prodMk hK)
  refine ⟨fun x => G (J x, K x) x, hF, fun v' _ => ?_⟩
  refine ⟨hF.comp (measurable_id.prodMk measurable_const), ?_⟩
  have hgood : ∀ n : ℤ × ℤ, ∀ᵐ h ∂plaw p,
      let y := canon p.r (shift h (v' - n.2 * p.r - n.1 * s))
      (offGraph (.plane p.r) p u (n.2 * p.r) y).continuation p u (n.2 * p.r) y ∧
        ∀ a : OffRay, a.continuation p u (n.2 * p.r) y →
          (offGraph (.plane p.r) p u (n.2 * p.r) y).same a := by
    intro n
    have h1 : ∀ᵐ y ∂(plaw p).map (fun h => canon p.r (shift h (v' - n.2 * p.r - n.1 * s))),
        (offGraph (.plane p.r) p u (n.2 * p.r) y).continuation p u (n.2 * p.r) y ∧
          ∀ a : OffRay, a.continuation p u (n.2 * p.r) y →
            (offGraph (.plane p.r) p u (n.2 * p.r) y).same a := by
      rw [plaw_turn hp]
      exact (hO _).2
    exact ae_of_ae_map (measurable_canon_shift _ _).aemeasurable h1
  show ∀ᵐ h ∂plaw p, _
  filter_upwards [ae_all_iff.2 hgood, plaw_unit hp] with h hh hcu
  have hn := hh (J (h, v'), K (h, v'))
  set j := J (h, v') with hj
  set k := K (h, v') with hk'
  set a := v' - k * p.r - j * s with ha
  have hmem : shift h a (unitTest ⊤) ∈ Ico 0 p.r := by
    have h1 : shift h a (unitTest ⊤) = (h (unitTest ⊤) + v' - j * s) - k * p.r := by
      rw [shift_apply, mass_unitTest, mul_one, ha]
      ring
    rw [h1]
    have h2 : k = ⌊(h (unitTest ⊤) + v' - j * s) / p.r⌋ := rfl
    have h3 := Int.floor_le ((h (unitTest ⊤) + v' - j * s) / p.r)
    have h4 := Int.lt_floor_add_one ((h (unitTest ⊤) + v' - j * s) / p.r)
    rw [← h2] at h3 h4
    rw [le_div_iff₀ hr] at h3
    rw [div_lt_iff₀ hr] at h4
    constructor <;> linarith
  have hcan : canon p.r (shift h a) = shift h a := by
    have h1 : ⌊shift h a (unitTest ⊤) / p.r⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg hmem.1 hr.le, (div_lt_one hr).2 hmem.2⟩
    rw [canon, h1, neg_zero, Int.cast_zero, zero_mul, shift_zero]
  simp only [hcan] at hn
  have hread : ∀ (d : TravelDisk) (w : ℂ) (l : Sheet),
      TravelDisk.read (U := ⊤) d p w (k * p.r) l (shift h a) =
        TravelDisk.read (U := ⊤) d p w v' l h := by
    intro d w l
    refine read_turn d w l h (j := j) ?_
    rw [hs, ha]
    ring
  have hcont : ∀ e : OffRay, e.continuation (U := ⊤) p u (k * p.r) (shift h a) ↔
      e.continuation (U := ⊤) p u v' h := by
    intro e
    unfold OffRay.continuation
    simp only [hread]
  exact ⟨(hcont _).1 hn.1, fun e he => hn.2 e ((hcont e).2 he)⟩

end IGBlueprint.PrintedIV.P8d
