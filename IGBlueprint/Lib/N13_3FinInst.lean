import IGBlueprint.Lib.N13_3FinKer
import IGBlueprint.Lib.N13_3FinMain
import IGBlueprint.Lib.N13_2FinRed
import IGBlueprint.Lib.N13_2FinOv

/-!
# Node 13.3: the abstract system of a profile

`Spec`: the data of the two conditional laws of a profile. `exists_sys`: they exist and satisfy the abstract
conditions `Sys.Ok`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N13_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin IGBlueprint.Lib.N13_1Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The system of the profile `p` with the end segments at level `n`. -/
structure Spec (k n : ℝ) (p : Profile) (T : Sys Curve Shields StubPair) : Prop where
  ok : T.Ok
  he : T.e = takeStubs n
  hX : T.X₀ = Md
  hG : T.Gd = GP
  kb : ∀ x, Middle x → T.kb x = whole.base k (takeStubs n x)
  ks : ∀ x, Middle x → T.ks x = (shieldLaw k .left (p.wall .left) x).prod (shieldLaw k .right (p.wall .right) x)
  kg : ∀ w ∈ GP, T.kg w = (ch w.2).base k (takeStubs n w.1)
  ha : T.a = fun x => ENNReal.ofReal (fa k n p x)
  hb : T.b = fun w => ENNReal.ofReal (fb k n p w)

variable {k n : ℝ} {p : Profile}

/-- The shields of a middle path fit it. -/
theorem shl_gp (hk : ordinary k) (hp : p.valid) {x : Curve} (hx : Middle x) :
    ∀ᵐ s ∂(shieldLaw k .left (p.wall .left) x).prod (shieldLaw k .right (p.wall .right) x), (x, s) ∈ GP := by
  rw [← wk_shields hp hk hx]
  exact (ae_map_iff measurable_shields.aemeasurable (measurableSet_gp.preimage measurable_prodMk_left)).2
    (wk_safe (fam hk) hp hx)

theorem exists_sys (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hn : 0 < n) :
    ∃ T : Sys Curve Shields StubPair, Spec k n p T := by
  obtain ⟨κb, eb⟩ := exists_kb hk hp hw hn
  obtain ⟨κg, eg⟩ := exists_kg hk hp hw hn
  obtain ⟨κl, el⟩ := exists_kl hk hp .left
  obtain ⟨κr, er⟩ := exists_kl hk hp .right
  have eb1 : ∀ x, Middle x → κb x = whole.base k (takeStubs n x) := fun x hx => by
    rw [eb, ite_eq_left (show x ∈ Md from hx)]
  have eg1 : ∀ w ∈ GP, κg w = (ch w.2).base k (takeStubs n w.1) := fun w hw => by rw [eg, ite_eq_left hw]
  have P0 := fun (x : Curve) (hx : Middle x) => part_two good_none hp hw hk (adm_none hx hn).2.1
  have P1 := fun (w : Curve × Shields) (h : w ∈ GP) => part_two (good_gp h) hp hw hk (adm_gp h hn).2.1
  have pb : IsMarkovKernel κb := ⟨fun x => by
    rw [eb]; split_ifs with h
    · exact (P0 x h).2.1
    · infer_instance⟩
  have pg : IsMarkovKernel κg := ⟨fun w => by
    rw [eg]; split_ifs with h
    · exact (P1 w h).2.1
    · infer_instance⟩
  have pl : IsMarkovKernel κl := ⟨fun x => by
    rw [el]; split_ifs with h
    · exact (shl_facts hk (hp.1 _) _ h).1
    · infer_instance⟩
  have pr : IsMarkovKernel κr := ⟨fun x => by
    rw [er]; split_ifs with h
    · exact (shl_facts hk (hp.1 _) _ h).1
    · infer_instance⟩
  have es : ∀ x, Middle x → (κl ×ₖ κr) x =
      (shieldLaw k .left (p.wall .left) x).prod (shieldLaw k .right (p.wall .right) x) := fun x hx => by
    rw [Kernel.prod_apply, el, er, ite_eq_left (show x ∈ Md from hx), ite_eq_left (show x ∈ Md from hx)]
  have gp1 : ∀ x s, (x, s) ∈ GP → κg (x, s) = (ch s).base k (takeStubs n x) := fun x s h => eg1 _ h
  refine ⟨⟨takeStubs n, Md, GP, κb, κl ×ₖ κr, κg, fun x => ENNReal.ofReal (fa k n p x),
    fun w => ENNReal.ofReal (fb k n p w)⟩, ⟨pb, inferInstance, pg, measurableSet_middle, measurableSet_gp,
      measurableSet_eq_fun ((measurable_stubs n).comp measurable_fst) ((measurable_stubs n).comp measurable_snd),
      (measurable_fa hp hw hn).ennreal_ofReal, (measurable_fb hp hw hn).ennreal_ofReal,
      fun x => (ENNReal.ofReal_pos.2 (fa_pos hp hw hn x)).ne', fun _ => ENNReal.ofReal_ne_top,
      fun w => (ENNReal.ofReal_pos.2 (fb_pos hp hw hn w)).ne', fun _ => ENNReal.ofReal_ne_top,
      ?_, fun w h => gp_middle h, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, eb1, es, eg1, rfl, rfl⟩
  · intro x hx
    show ∀ᵐ s ∂(κl ×ₖ κr) x, (x, s) ∈ GP
    rw [es x hx]
    exact shl_gp hk hp hx
  · intro w h
    show ∀ᵐ y ∂κg w, (y, w.2) ∈ GP ∧ takeStubs n y = takeStubs n w.1
    rw [eg1 w h]
    exact (P1 w h).2.2.1.mono fun y hy => ⟨gp_region (gp_usable h) hy.2.2.1 hy.2.2.2.1, hy.2.2.2.2⟩
  · intro x hx
    show ∀ᵐ y ∂κb x, y ∈ Md ∧ takeStubs n y = takeStubs n x
    rw [eb1 x hx]
    exact (P0 x hx).2.2.1.mono fun y hy => ⟨hy.2.2.1, hy.2.2.2.2⟩
  · intro x y s h1 h2 h3
    show κg (x, s) = κg (y, s)
    rw [gp1 x s h1, gp1 y s h2, show takeStubs n x = takeStubs n y from h3]
  · intro x y hx hy h3
    show κb x = κb y
    rw [eb1 x hx, eb1 y hy, show takeStubs n x = takeStubs n y from h3]
  · intro w h
    show κg w ≪ κb w.1
    rw [eg1 w h, eb1 w.1 (gp_middle h)]
    exact N13_2Fin.base_ac hk (good_gp h) (adm_gp h hn).2.1 (adm_none (gp_middle h) hn).2.1
  · intro x y hx hy h3
    show CommonPart ((κl ×ₖ κr) x) ((κl ×ₖ κr) y)
    have h1 := adm_none (n := n) hy hn
    rw [← show takeStubs n x = takeStubs n y from h3] at h1
    have h2 := (N13_2Fin.overlap hk hp (adm_none hx hn) h1).2
    rw [K_eq hw, K_eq hw, wk_shields hp hk hx, wk_shields hp hk hy] at h2
    rw [es x hx, es y hy]
    exact h2

end IGBlueprint.Lib.N13_3Fin
