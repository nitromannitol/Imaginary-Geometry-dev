import IGBlueprint.Lib.N11_4SdeRoot
import IGBlueprint.Lib.N11_4Rdd2Mid
import IGBlueprint.Lib.N11_4GekTop

/-! # Node 11.4, the walk side: an ANALYTIC good set is enough for the middle

`MidPartA` is `MidPart` with a good set `G` which is only `Ana` (`N11_4Rdd2Ana`), and the bound of the log factor is asked on `G` only.
`midPart_of_ana : MidPartA Adm i k p → MidPart Adm i k p`. `walkFor_of_open` puts the four parts of both walks together, for the labels
`AdmUsedK`, which exist (`N11_4Gek.schemeKept`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sde
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2
open Strand (Based)

/-- `MidData` with an analytic good set. -/
structure MidDataA where
  R : Kernel ((Curve × Curve) × Curve) Curve
  g : (View × (Curve × Curve)) × Curve → ℝ
  G : Set ((View × (Curve × Curve)) × Curve)
  fin : IsFiniteKernel R
  meas : Measurable g
  ana : Ana G

attribute [instance] MidDataA.fin

/-- The law of the arc, as `MidData.ker`. -/
def MidDataA.ker (Q : MidDataA) (v : View) : Kernel (Curve × Curve) Curve :=
  (Q.R.comap (fun u : Curve × Curve => (v.1, u.1)) (by fun_prop)).withDensity
    fun u m => ENNReal.ofReal (Real.exp (Q.g ((v, u), m)))

variable {A : Scheme}

/-- `MidHolds` with the good set `G`. -/
structure MidHoldsA (Q : MidDataA) (Φ : Strand A) (M : ℝ) : Prop where
  bdd : ∀ z ∈ Q.G, |Q.g z| ≤ M
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ Q.ker (Φ.view x y)
  full : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, ∀ᵐ m ∂Q.R ((Φ.view x y).1, u.1), ((Φ.view x y, u), m) ∈ Q.G

/-- `MidNear` with the good set `G`. -/
def MidNearA (Q : MidDataA) (Φ : Strand A) (R ε : ℝ) : Prop :=
  ∀ (v v' : View) (u : Curve × Curve) (m m' : Curve), ((v, u), m) ∈ Q.G → ((v', u), m') ∈ Q.G → v.2 = v'.2 →
    Φ.Match R v.1 v'.1 (u.1.join m) (u.1.join m') → |Q.g ((v, u), m) - Q.g ((v', u), m')| ≤ ε

/-- **The middle, with an analytic good set.** -/
def MidPartA (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∃ (M Dm : ℝ) (Q : Copy A → ℝ → MidDataA), 0 < M ∧
      (∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → MidHoldsA (Q C D) Φ M) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → p.clearEnds (D - 2*R) → MidNearA (Q C D) Φ R ε

/-! ### The relation -/

/-- `Match` in words which do not need the junctions. -/
def Mat (i : Bool) (s : Side) (C : Copy A) (p : Profile) (L D R : ℝ) (w w' : Curve × Curve) (r r' : Curve) : Prop :=
  w.1 = w'.1 ∧ ∃ z t : Output, C.matchEnds p L D R z t ∧
    if i then w.2 = w'.2 ∧ r = (WalkSide s z.1).1 ∧ r' = (WalkSide s t.1).1
    else w.2 = (WalkSide s z.1).1 ∧ r = (WalkSide s z.1).2 ∧ w'.2 = (WalkSide s t.1).1 ∧ r' = (WalkSide s t.1).2

theorem Mat.anti {i : Bool} {s : Side} {C : Copy A} {p : Profile} {L D R R' : ℝ} (hR : R ≤ R') {w w' : Curve × Curve}
    {r r' : Curve} (h : Mat i s C p L D R' w w' r r') : Mat i s C p L D R w w' r r' :=
  ⟨h.1, h.2.choose, h.2.choose_spec.choose, matchEnds_anti hR h.2.choose_spec.choose_spec.1, h.2.choose_spec.choose_spec.2⟩

theorem meas_walkSide (s : Side) : Measurable fun w : Walks => WalkSide s w := by
  cases s
  · exact measurable_fst
  · exact measurable_snd

theorem ana_mat (i : Bool) (s : Side) (C : Copy A) (p : Profile) (L D R : ℝ) :
    Ana {q : ((Curve × Curve) × Curve) × ((Curve × Curve) × Curve) | Mat i s C p L D R q.1.1 q.2.1 q.1.2 q.2.2} := by
  have h0 : Ana {q : ((Curve × Curve) × Curve) × ((Curve × Curve) × Curve) | q.1.1.1 = q.2.1.1} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).ana
  have hz : Measurable fun q : (((Curve × Curve) × Curve) × ((Curve × Curve) × Curve)) × (Output × Output) => WalkSide s q.2.1.1 :=
    (meas_walkSide s).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have ht : Measurable fun q : (((Curve × Curve) × Curve) × ((Curve × Curve) × Curve)) × (Output × Output) => WalkSide s q.2.2.1 :=
    (meas_walkSide s).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h1 : Ana {q : (((Curve × Curve) × Curve) × ((Curve × Curve) × Curve)) × (Output × Output) |
      C.matchEnds p L D R q.2.1 q.2.2 ∧
        if i then q.1.1.1.2 = q.1.2.1.2 ∧ q.1.1.2 = (WalkSide s q.2.1.1).1 ∧ q.1.2.2 = (WalkSide s q.2.2.1).1
        else q.1.1.1.2 = (WalkSide s q.2.1.1).1 ∧ q.1.1.2 = (WalkSide s q.2.1.1).2 ∧
          q.1.2.1.2 = (WalkSide s q.2.2.1).1 ∧ q.1.2.2 = (WalkSide s q.2.2.1).2} := by
    refine Ana.inter ((ana_matchEnds C p L D R).preimage measurable_snd) (MeasurableSet.ana ?_)
    cases i
    · exact (measurableSet_eq_fun (by fun_prop) hz.fst).inter ((measurableSet_eq_fun (by fun_prop) hz.snd).inter
        ((measurableSet_eq_fun (by fun_prop) ht.fst).inter (measurableSet_eq_fun (by fun_prop) ht.snd)))
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter ((measurableSet_eq_fun (by fun_prop) hz.fst).inter
        (measurableSet_eq_fun (by fun_prop) ht.fst))
  have h2 := h0.inter h1.proj
  convert h2 using 1
  ext q
  constructor
  · rintro ⟨a, z, t, b⟩
    exact ⟨a, (z, t), b⟩
  · rintro ⟨a, ⟨z, t⟩, b⟩
    exact ⟨a, z, t, b⟩

/-- The points with the same missing ends and the same way up to the end of the crossing, whose records match. -/
def rel (i : Bool) (s : Side) (C : Copy A) (p : Profile) (L D R : ℝ) :
    Set (((View × (Curve × Curve)) × Curve) × ((View × (Curve × Curve)) × Curve)) :=
  ({x | x.1.1.1.2 = x.2.1.1.2} ∩ {x | x.1.1.2 = x.2.1.2}) ∩
    {x | Mat i s C p L D R x.1.1.1.1 x.2.1.1.1 (x.1.1.2.1.join x.1.2) (x.2.1.2.1.join x.2.2)}

theorem ana_rel (i : Bool) (s : Side) (C : Copy A) (p : Profile) (L D R : ℝ) : Ana (rel i s C p L D R) := by
  have mj : Measurable fun x : (View × (Curve × Curve)) × Curve => (x.1.1.1, x.1.2.1.join x.2) :=
    (by fun_prop : Measurable fun x : (View × (Curve × Curve)) × Curve => x.1.1.1).prodMk
      (CurveMeas.measurable_join.comp
        (by fun_prop : Measurable fun x : (View × (Curve × Curve)) × Curve => (x.1.2.1, x.2)))
  exact Ana.inter (MeasurableSet.ana ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))))
    ((ana_mat i s C p L D R).preimage ((mj.comp measurable_fst).prodMk (mj.comp measurable_snd)))

/-! ### The Borel good set -/

/-- **`MidPart` from its version with an analytic good set.** -/
theorem midPart_of_ana {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile} (h : MidPartA Adm i k p) :
    MidPart Adm i k p := by
  filter_upwards [h] with L hL A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨M, Dm, Q, hM, H, N⟩ := hL A hA J₀ J₁ hB₀ hB₁ s
  choose ρ hρ using fun j : ℕ => eventually_atTop.1 (N (1/((j:ℝ)+1)) (by positivity))
  let g' : Copy A → ℝ → (View × (Curve × Curve)) × Curve → ℝ := fun C D z => max (-M) (min M ((Q C D).g z))
  have hg' : ∀ C D, Measurable (g' C D) := fun C D => measurable_const.max (measurable_const.min (Q C D).meas)
  have heq : ∀ C D z, |(Q C D).g z| ≤ M → g' C D z = (Q C D).g z := fun C D z hz => by
    have := abs_le.1 hz
    show max (-M) (min M _) = _
    rw [min_eq_right this.2, max_eq_right this.1]
  have key : ∀ (C : Copy A) (D : ℝ), ∃ T : Set ((View × (Curve × Curve)) × Curve), MeasurableSet T ∧ (Q C D).G ⊆ T ∧
      ∀ (j : ℕ) (D₀ D₁ : ℝ), (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm → p.clearEnds (D - 2*ρ j) →
        ∀ x ∈ T, ∀ y ∈ T, (x, y) ∈ rel i s C p L D (ρ j) → |g' C D x - g' C D y| ≤ 3 * (1/((j:ℝ)+1)) := by
    intro C D
    by_cases ht : ∃ D₀ D₁, (⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩ : Strand A).OK Dm
    · obtain ⟨D₀, D₁, ht⟩ := ht
      have hb := (H C D D₀ D₁ ht).bdd
      obtain ⟨T, h1, h2, h3⟩ := exists_hull_ana (Q C D).ana (hg' C D)
        (r := fun j => {x | p.clearEnds (D - 2*ρ j) ∧ x ∈ rel i s C p L D (ρ j)}) (fun j => by
          by_cases hc : p.clearEnds (D - 2*ρ j)
          · simpa [hc] using ana_rel i s C p L D (ρ j)
          · simpa [hc] using (MeasurableSet.empty
              (α := ((View × (Curve × Curve)) × Curve) × ((View × (Curve × Curve)) × Curve))).ana)
        (ε := fun j => 1/((j:ℝ)+1)) (fun j => by positivity) (by
          rintro j ⟨⟨v, u⟩, m⟩ hx ⟨⟨v', u'⟩, m'⟩ hy ⟨hc, ⟨h1, h2⟩, h3⟩
          obtain rfl : u = u' := h2
          rw [heq C D _ (hb _ hx), heq C D _ (hb _ hy)]
          exact hρ j (ρ j) le_rfl C D D₀ D₁ ht hc v v' u m m' hx hy h1 h3)
      exact ⟨T, h1, h2, fun j _ _ _ hc x hx y hy hxy => h3 j x hx y hy ⟨hc, hxy⟩⟩
    · exact ⟨univ, MeasurableSet.univ, subset_univ _, fun j D₀ D₁ h => (ht ⟨D₀, D₁, h⟩).elim⟩
  choose T m1 m2 m3 using key
  refine ⟨M, Dm, fun C D => ⟨(Q C D).R, g' C D, T C D, (Q C D).fin, hg' C D, m1 C D⟩, hM, fun C D D₀ D₁ => ?_, fun ε hε => ?_⟩
  · intro Φ hΦ
    obtain ⟨hb, hl, hf⟩ := H C D D₀ D₁ hΦ
    set Q' : MidData := ⟨(Q C D).R, g' C D, T C D, (Q C D).fin, hg' C D, m1 C D⟩ with hQ'
    have hm : ∀ v, Measurable (Function.uncurry fun (u : Curve × Curve) (m : Curve) =>
        ENNReal.ofReal (Real.exp (g' C D ((v, u), m)))) := fun v =>
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hg' C D).comp (by fun_prop)))
    have hn : ∀ v, Measurable (Function.uncurry fun (u : Curve × Curve) (m : Curve) =>
        ENNReal.ofReal (Real.exp ((Q C D).g ((v, u), m)))) := fun v =>
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Q C D).meas.comp (by fun_prop)))
    have hk : ∀ v u, Q'.ker v u = ((Q C D).R (v.1, u.1)).withDensity fun m => ENNReal.ofReal (Real.exp (g' C D ((v, u), m))) :=
      fun v u => Kernel.withDensity_apply _ (hm v) u
    have hk' : ∀ v u, (Q C D).ker v u =
        ((Q C D).R (v.1, u.1)).withDensity fun m => ENNReal.ofReal (Real.exp ((Q C D).g ((v, u), m))) :=
      fun v u => Kernel.withDensity_apply _ (hn v) u
    have hlaw : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ Q'.ker (Φ.view x y) := by
      intro x hx
      filter_upwards [hl x hx, hf x hx] with y h1 h2
      have : IsSFiniteKernel ((Q C D).ker (Φ.view x y)) := by
        unfold MidDataA.ker
        exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ fun _ _ => ENNReal.ofReal_ne_top
      have : IsSFiniteKernel (Q'.ker (Φ.view x y)) := by
        unfold MidData.ker
        exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ fun _ _ => ENNReal.ofReal_ne_top
      rw [h1]
      refine Measure.compProd_congr ?_
      filter_upwards [h2] with u hu
      rw [hk, hk']
      refine withDensity_congr_ae ?_
      filter_upwards [hu] with m hm
      rw [heq C D _ (hb _ hm)]
    refine ⟨fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, hlaw, fun x hx => ?_⟩
    filter_upwards [hlaw x hx, hf x hx] with y h1 h2
    rw [h1]
    have : IsSFiniteKernel (Q'.ker (Φ.view x y)) := by
      unfold MidData.ker
      exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ fun _ _ => ENNReal.ofReal_ne_top
    by_cases hs : SFinite (Φ.law₀ x y)
    · refine (Measure.ae_compProd_iff ((m1 C D).preimage (by fun_prop :
        Measurable fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)))).2 ?_
      filter_upwards [h2] with u hu
      rw [hk]
      exact (withDensity_absolutelyContinuous _ _).ae_le (hu.mono fun m hm => m2 C D hm)
    · rw [Measure.compProd_of_not_sfinite _ _ hs]
      exact ae_zero.symm ▸ Filter.eventually_bot
  · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε/3 by positivity)
    filter_upwards [eventually_ge_atTop (ρ j)] with R hR C D D₀ D₁ Φ hΦ hc v v' u m m' hx hy hv hm
    have hc' : p.clearEnds (D - 2*ρ j) := ⟨hc.1.trans_le (by linarith), fun s i => (hc.2 s i).trans_le (by linarith)⟩
    have := m3 C D j D₀ D₁ hΦ hc' _ hx _ hy ⟨⟨hv, rfl⟩, Mat.anti hR hm⟩
    exact this.trans (by linarith)

/-! ### The open parts of the walk side -/

/-- The four open parts of one walk, for the labels which satisfy `Kept`. -/
structure OpenParts (i : Bool) : Prop where
  dep : ∀ k p, ordinary k → p.valid → p.one = none → DepPart N11_4Gek.AdmUsedK i k p
  mid : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA N11_4Gek.AdmUsedK i k p
  arr : ∀ k p, ordinary k → p.valid → p.one = none → ArrPart N11_4Gek.AdmUsedK i k p
  join : ∀ k p, ordinary k → p.valid → p.one = none → JoinPart N11_4Gek.AdmUsedK i k p

/-- **The walk side of node 11.4 from its eight open parts.** -/
theorem walkFor_of_open (h₁ : OpenParts true) (h₂ : OpenParts false) : R11w.Jn.WalkFor N11_4Gek.AdmUsedK :=
  walkFor_of_parts (fun h => h.used)
    ⟨h₁.dep, fun k p a b c => midPart_of_ana (h₁.mid k p a b c), h₁.arr, h₁.join⟩
    ⟨h₂.dep, fun k p a b c => midPart_of_ana (h₂.mid k p a b c), h₂.arr, h₂.join⟩

end IGBlueprint.Lib.N11_4Sde
