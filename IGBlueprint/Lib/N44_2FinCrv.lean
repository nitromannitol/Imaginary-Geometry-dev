import IGBlueprint.Lib.N44_2FinObs
import IGBlueprint.Lib.N44_2FinFrm
import IGBlueprint.Lib.N44_2FinEsy
import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N36_2FinPhyMap
import IGBlueprint.Lib.N15_8FinOut
import IGBlueprint.Lib.N7_4FinY2

/-!
# Node 44.2, step `EdgeStep`: the curve to a boundary target

`tc c e`: the curve `c` up to its first visit of `e`, moved so that `e` is the pole. `tc_vst`: the seeds visited before `e` are visited by `tc c e` in
the same order, and its pasts are the moved pasts of `c`. `hq_back`: a collapse of the half path of `tc c e` onto a stage is the projection of `c` to `e`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_1Fin
open IGBlueprint.Lib.N33_1FinBd (mob_target)

local notation "I" => unitInterval

/-- The time of the target. -/
def Te (c : Curve) (e : ℝ) : ℝ := c.firstTime {realPt e}

/-- The curve to the target, with the target at the pole. -/
def tc (c : Curve) (e : ℝ) : Curve := (c.through {realPt e}).map (targetMap (-e))

/-- The seeds visited before the target. -/
def Jq (c : Curve) (z : SeedList) (e : ℝ) : Set ℕ := {j | vis c z j < Te c e}

/-- The moved seeds. -/
def yq (z : SeedList) (e : ℝ) (j : ℕ) : ℂ := psi (-e) (z j)

theorem targ_inv {e : ℝ} (he : e ≠ 0) (x : Sph) : targetMap (-e) (targetMap e x) = x := by
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  rcases eq_or_ne x pole with rfl | hx
  · show targetMap (-e) (pt (e : ℂ)) = pole
    show (if (e : ℂ) = -((-e : ℝ) : ℂ) then pole else _) = pole
    rw [ite_eq_left (by push_cast; ring)]
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  by_cases hz : z = -(e : ℂ)
  · have h1 : targetMap e (pt z) = pole := ite_eq_left hz
    show targetMap (-e) (targetMap e (pt z)) = pt z
    rw [h1, hz]
    show pt ((-e : ℝ) : ℂ) = _
    push_cast; rfl
  · have hs := sum_ne hz
    show targetMap (-e) (targetMap e (pt z)) = pt z
    have hw : (e : ℂ) * z / (e + z) ≠ -((-e : ℝ) : ℂ) := by
      push_cast
      rw [neg_neg, Ne, div_eq_iff hs]
      intro h
      have : (e : ℂ) * e = 0 := by linear_combination -h
      exact he' (mul_self_eq_zero.1 this)
    rw [target_pt hz, target_pt hw]
    congr 1
    have h2 : ((-e : ℝ) : ℂ) + (e : ℂ) * z / (e + z) ≠ 0 := sum_ne hw
    rw [div_eq_iff h2]
    push_cast
    field_simp
    ring

theorem targ_inv' {e : ℝ} (he : e ≠ 0) (x : Sph) : targetMap e (targetMap (-e) x) = x := by
  have := targ_inv (neg_ne_zero.2 he) x
  rwa [neg_neg] at this

theorem real_cl (e : ℝ) : realPt e ∈ closure half := N9_8.realPt_mem_closure_half e

section
variable {z : SeedList} {A : Side → ℕ → Curve} {c : Curve} {e : ℝ} (hL : Legs z A) (hF : Fills z A c) (he : e ≠ 0)
include hF he

theorem Te_facts : 0 < Te c e ∧ Te c e < 1 ∧ c.run (Te c e) = realPt e ∧ ∀ t, 0 ≤ t → t < Te c e → c.run t ≠ realPt e := by
  have h1 : realPt e ∈ c.trace := by rw [hF.cross.2.2]; exact real_cl e
  have h0 : realPt e ≠ c.start := by
    rw [hF.cross.1]
    intro h
    exact he (by exact_mod_cast OnePoint.coe_injective h)
  obtain ⟨a1, a2, a3, a4⟩ := N36_2Fin.first_facts h1 h0
  refine ⟨a1, lt_of_le_of_ne a2.2 fun h => ?_, a3, a4⟩
  rw [show c.firstTime {realPt e} = 1 from h, show c.run 1 = pole from hF.cross.2.1] at a3
  exact OnePoint.coe_ne_infty _ a3.symm

theorem tc_eq : tc c e = Curve.ofFun fun u => targetMap (-e) (c.run (Te c e * u)) := by
  obtain ⟨a1, a2, -, -⟩ := Te_facts hF he
  refine N1_2.ofFun_congr fun u hu => ?_
  show targetMap (-e) ((c.part 0 (Te c e)).run u) = _
  rw [N1_1.part_run c ⟨a1.le, a2.le⟩ hu]

theorem tc_iso : ∃ E : I ≃o I, ∀ u : I, (tc c e).run (E u) = targetMap (-e) (c.run (Te c e * u)) := by
  obtain ⟨a1, a2, -, -⟩ := Te_facts hF he
  have hmaps : ∀ u ∈ I, Te c e * u ∈ I := fun u hu => ⟨mul_nonneg a1.le hu.1, by nlinarith [hu.1, hu.2]⟩
  rw [tc_eq hF he]
  refine N36_2Fin.run_iso ((mob_target (neg_ne_zero.2 he)).cont.comp_continuousOn ((N1_2.continuousOn_run c).comp (by fun_prop) hmaps)) ?_
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  obtain ⟨i, hi⟩ := vis_between hF.visits (hmaps a ha).1 (mul_lt_mul_of_pos_left hab a1) (hmaps b hb).2
  have h1 := vis_spec hF.visits i
  have h2 := hn (vis c z i / Te c e) ⟨(le_div_iff₀ a1).2 (by linarith [hi.1]), (div_le_iff₀ a1).2 (by linarith [hi.2])⟩
  rw [mul_div_cancel₀ _ a1.ne', h1.2.1] at h2
  have h3 := (mob_target (neg_ne_zero.2 he)).bij.1 h2
  exact hi.1.ne (h1.2.2 _ (hmaps a ha) h3.symm)

include hL in
/-- **The curve to the target visits the seeds before the target in the same order.** -/
theorem tc_vst : ∃ t : ℕ → ℝ, Vst (tc c e) (Jq c z e) (yq z e) t ∧ (∀ i ∈ Jq c z e, ∀ j ∈ Jq c z e, t j < t i ↔ vis c z j < vis c z i) ∧
    ∀ i ∈ Jq c z e, ((tc c e).part 0 (t i)).trace = targetMap (-e) '' (c.run '' Icc 0 (vis c z i)) := by
  obtain ⟨a1, a2, a3, a4⟩ := Te_facts hF he
  obtain ⟨E, hE⟩ := tc_iso hF he
  set T := Te c e with hT
  have he' : -e ≠ 0 := neg_ne_zero.2 he
  have hm := mob_target he'
  have hmaps : ∀ u ∈ I, T * u ∈ I := fun u hu => ⟨mul_nonneg a1.le hu.1, by nlinarith [hu.1, hu.2]⟩
  have hv := fun i => vis_spec hF.visits i
  have hu : ∀ i ∈ Jq c z e, vis c z i / T ∈ I ∧ vis c z i / T < 1 := fun i hi => by
    have h1 : vis c z i / T < 1 := (div_lt_one a1).2 hi
    exact ⟨⟨div_nonneg (hv i).1.1 a1.le, h1.le⟩, h1⟩
  have hsur : ∀ s ∈ I, ∃ u : I, (E u : ℝ) = s := fun s hs => ⟨E.symm ⟨s, hs⟩, by rw [E.apply_symm_apply]⟩
  have E0 : E 0 = 0 := map_bot E
  have E1 : E 1 = 1 := map_top E
  set t : ℕ → ℝ := fun j => E (projIcc 0 1 zero_le_one (vis c z j / T)) with ht
  have htj : ∀ j (hj : j ∈ Jq c z e), t j = E ⟨vis c z j / T, (hu j hj).1⟩ := fun j hj => by
    simp only [ht, projIcc_of_mem zero_le_one (hu j hj).1]
  have hseed : ∀ j, targetMap (-e) (pt (z j)) = pt (yq z e j) ∧ yq z e j ∈ QuantumZipper.H := fun j => hm.at (hL.seeds.1.1 ⟨j, rfl⟩)
  have hrunj : ∀ j ∈ Jq c z e, (tc c e).run (t j) = pt (yq z e j) := fun j hj => by
    rw [htj j hj, hE]
    show targetMap (-e) (c.run (T * (vis c z j / T))) = _
    rw [mul_div_cancel₀ _ a1.ne', (hv j).2.1, (hseed j).1]
  have hdens : ∀ u v : I, u < v → ∃ j ∈ Jq c z e, (E u : ℝ) < t j ∧ t j < E v := fun u v huv => by
    obtain ⟨j, hj⟩ := vis_between hF.visits (hmaps u u.2).1 (mul_lt_mul_of_pos_left (show (u:ℝ) < v from huv) a1) (hmaps v v.2).2
    have hjJ : j ∈ Jq c z e := hj.2.trans_le (mul_le_of_le_one_right a1.le v.2.2)
    refine ⟨j, hjJ, ?_⟩
    rw [htj j hjJ]
    refine ⟨E.strictMono ?_, E.strictMono ?_⟩
    · show (u:ℝ) < vis c z j / T
      rw [lt_div_iff₀ a1]; linarith [hj.1]
    · show vis c z j / T < (v:ℝ)
      rw [div_lt_iff₀ a1]; linarith [hj.2]
  have hcv : N48_3Fin.Cv (tc c e) := by
    refine ⟨?_, ?_, ?_, ?_, fun a b hab => ?_⟩
    · have := hE 0
      rw [E0] at this
      show (tc c e).run ((0:I):ℝ) = pt 0
      rw [this, show T * ((0:I):ℝ) = 0 from mul_zero T, show c.run 0 = pt 0 from hF.cross.1, target_pt (by push_cast; simpa using Ne.symm (by exact_mod_cast he : (e:ℂ) ≠ 0))]
      simp
    · have := hE 1
      rw [E1] at this
      show (tc c e).run ((1:I):ℝ) = pole
      rw [this, show T * ((1:I):ℝ) = T from mul_one T, a3]
      exact targ_inv he pole
    · ext s
      constructor
      · rintro ⟨hs, h1⟩
        obtain ⟨u, rfl⟩ := hsur s hs
        rw [hE, ← targ_inv he pole] at h1
        have h2 := hm.bij.1 h1
        have h3 : ¬ T * u < T := fun h4 => a4 _ (hmaps u u.2).1 h4 h2
        have h4 : u = 1 := Subtype.ext (le_antisymm u.2.2 (by
          by_contra h5
          push Not at h5
          exact h3 (mul_lt_of_lt_one_right a1 h5)))
        rw [h4, E1]; rfl
      · rintro rfl
        refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
        have := hE 1
        rw [E1] at this
        show (tc c e).run ((1:I):ℝ) = pole
        rw [this, show T * ((1:I):ℝ) = T from mul_one T, a3]
        exact targ_inv he pole
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨u, rfl⟩ := hsur s hs
      rw [hE]
      exact hm.closed (hF.cross.2.2 ▸ ⟨_, hmaps u u.2, rfl⟩)
    · obtain ⟨j, hj, h1, h2⟩ := hdens (E.symm a) (E.symm b) (E.symm.strictMono hab)
      rw [E.apply_symm_apply] at h1 h2
      refine ⟨⟨t j, (E _).2⟩, h1, h2, ?_⟩
      show (tc c e).run (t j) ∈ half
      rw [hrunj j hj]; exact ⟨_, (hseed j).2, rfl⟩
  refine ⟨t, ⟨hcv, fun j => (hseed j).2, fun j hj => ?_, hrunj, fun j hj s hs h1 => ?_, fun u v hu0 huv hv1 => ?_⟩, fun i hi j hj => ?_, fun i hi => ?_⟩
  · refine ⟨(E _).2.1, ?_⟩
    rw [htj j hj]
    have : E ⟨vis c z j / T, (hu j hj).1⟩ < E 1 := E.strictMono (hu j hj).2
    rw [E1] at this; exact this
  · obtain ⟨u, rfl⟩ := hsur s ⟨hs.1, hs.2.le.trans (E _).2.2⟩
    rw [hE, ← (hseed j).1] at h1
    have h2 := (hv j).2.2 _ (hmaps u u.2) (hm.bij.1 h1)
    have h3 := hs.2
    rw [htj j hj] at h3
    have h4 : (u:ℝ) < vis c z j / T := E.lt_iff_lt.1 h3
    rw [lt_div_iff₀ a1] at h4
    linarith
  · obtain ⟨j, hj, h1, h2⟩ := hdens (E.symm ⟨u, hu0, huv.le.trans hv1⟩) (E.symm ⟨v, hu0.trans huv.le, hv1⟩) (E.symm.strictMono huv)
    rw [E.apply_symm_apply] at h1 h2
    exact ⟨j, hj, h1, h2⟩
  · rw [htj j hj, htj i hi]
    have : E ⟨vis c z j / T, (hu j hj).1⟩ < E ⟨vis c z i / T, (hu i hi).1⟩ ↔ vis c z j / T < vis c z i / T := E.lt_iff_lt
    exact this.trans (div_lt_div_iff_of_pos_right a1)
  · rw [htj i hi, N15_1.trace_part _ le_rfl (E _).2.1 (E _).2.2, ← image_comp]
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨u, rfl⟩ := hsur s ⟨hs.1, hs.2.trans (E _).2.2⟩
      have h1 : (u:ℝ) ≤ vis c z i / T := E.le_iff_le.1 hs.2
      rw [le_div_iff₀ a1] at h1
      exact ⟨T * u, ⟨(hmaps u u.2).1, by linarith⟩, (hE u).symm⟩
    · rintro ⟨s, hs, rfl⟩
      have h1 : s / T ≤ vis c z i / T := div_le_div_of_nonneg_right hs.2 a1.le
      have h2 : s / T ∈ I := ⟨div_nonneg hs.1 a1.le, h1.trans (hu i hi).1.2⟩
      refine ⟨E ⟨s / T, h2⟩, ⟨(E _).2.1, E.monotone h1⟩, ?_⟩
      rw [hE]
      show targetMap (-e) (c.run (T * (s / T))) = _
      rw [mul_div_cancel₀ _ a1.ne']; rfl

/-- **From the half path back to the curve.** -/
theorem hq_back {t : ℕ → ℝ} (hv : Vst (tc c e) (Jq c z e) (yq z e) t) {Y : Stage} (hc : (hq (tc c e) (yq z e)).collapse Y) (hY : Y.generated) :
    c.projectsTo half (realPt e) (Y.path.map (targetMap e)) := by
  have hm := mob_target he
  have h1 : realPt e ∈ c.trace := by rw [hF.cross.2.2]; exact real_cl e
  have h0 : realPt e ≠ c.start := by
    rw [hF.cross.1]
    intro h
    exact he (by exact_mod_cast OnePoint.coe_injective h)
  obtain ⟨T, hT⟩ := N48_3Fin.curveStep _ _ _ Y hv.follows hv.cv.finish hv.cv.pole hc hY
  obtain ⟨T', hT'⟩ := N36_2Fin.Phy.collapse_map hm.cont.continuousOn hm.bij.1.injOn hv.cv.sub N17_2Chart.pole_mem hT
  refine ⟨h1, ?_⟩
  rw [ite_eq_right h0]
  refine ⟨T', ?_⟩
  rw [hm.half.image_eq] at hT'
  have e1 : (tc c e).map (targetMap e) = c.through {realPt e} := by
    unfold tc
    rw [N15_8Fin.map_comp (mob_target (neg_ne_zero.2 he)).cont hm.cont,
      show targetMap e ∘ targetMap (-e) = id from funext fun x => targ_inv' he x, N7_4Fin.map_ident]
  rw [e1] at hT'
  exact hT'

end

end IGBlueprint.Lib.N44_2Fin
