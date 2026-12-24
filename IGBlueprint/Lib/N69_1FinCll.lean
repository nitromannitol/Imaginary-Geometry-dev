import IGBlueprint.Lib.N69_1FinThc
import IGBlueprint.Lib.N69_1FinFld
import IGBlueprint.Lib.N69_1FinTrn
import IGBlueprint.Lib.N40_4FinShp

/-!
# Node 69.1: the path of an angle in a chamber near the target

`Pg`: what is used of the plane at one field. `cll`: near the target the path of the angle in the field of a chamber contains the points of the line of
the angle in the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK dil)
open IGBlueprint.Lib.N48_4Fin (sgn)
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls)

variable {K b T T' θ : ℝ} {u : ℂ} {Z : BankPair} {X : Curve} {m : ℤ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ}

/-- The two lines of the banks in the plane. -/
def lo (K : ℝ) (x : WPField (sd (dual K)).r) : Passage := (wallLines (sd (dual K)) (walls (sd (dual K)) x)).1
def up (K : ℝ) (x : WPField (sd (dual K)).r) : Passage := (wallLines (sd (dual K)) (walls (sd (dual K)) x)).2
/-- The line of the angle. -/
def md (K θ : ℝ) (x : WPField (sd (dual K)).r) : ℝ → ℂ := (line (one θ) (sd (dual K)) (sectorField (sd (dual K)) x)).pos

/-- The logarithmic coordinates of the points of the list, on all sheets. -/
def Sl (u : ℂ) : Set ℂ := range fun i : ℤ × ℕ => deck i.1 (lg u (planeList i.2))

/-- **What is used of the plane**, at one field. -/
structure Pg (K : ℝ) (u : ℂ) (Tq : Set HField) (Gc : HField → Curve) (θ : ℝ) (x : WPField (sd (dual K)).r) : Prop where
  gd : Gd (sd (dual K)) (walls (sd (dual K)) x)
  lens : ∀ U, IsComp ((lo K x).gapRegion (up K x)) U → ∃ j : Lens, j.occupied (sd (dual K)) (walls (sd (dual K)) x) ∧ j.scaled ∧ points j.dom = U ∧ IsCompact (closure U)
  mid : Mid (lo K x) (up K x) (md K θ x)
  pln : ∀ j : Lens, j.occupied (sd (dual K)) (walls (sd (dual K)) x) → j.scaled → ∀ w' ∈ H, j.liftMap w' ∈ Sl u →
    ((∀ D F, wayG D K F (held θ) (sgn K (dilF ‖w'‖ (j.field (sd (dual K)) 0 (sectorField (sd (dual K)) x)))) =
        Gc (dilF ‖w'‖ (j.field (sd (dual K)) 0 (sectorField (sd (dual K)) x)))) ∧
      sgn K (dilF ‖w'‖ (j.field (sd (dual K)) 0 (sectorField (sd (dual K)) x))) ∈ Tq) ∧
    ∀ s : ℚ, ∀ w ∈ H, j.liftMap w = md K θ x s → pt ((‖w'‖ : ℂ)⁻¹ * w) ∈ (Gc (dilF ‖w'‖ (j.field (sd (dual K)) 0 (sectorField (sd (dual K)) x)))).trace

/-- From rational times to all times. -/
theorem all_times {j : Lens} (hL : LiftOK j) (ho : IsOpen (points j.dom)) {ϑ : ℝ → ℂ} (hϑ : Continuous ϑ) {ρ : ℝ} {A : Set Sph} (hA : IsClosed A)
    (h : ∀ s : ℚ, ∀ w ∈ H, j.liftMap w = ϑ s → pt ((ρ : ℂ)⁻¹ * w) ∈ A) {s : ℝ} {w : ℂ} (hw : w ∈ H) (hs : j.liftMap w = ϑ s) :
    pt ((ρ : ℂ)⁻¹ * w) ∈ A := by
  have h0 : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hc : SupercriticalConformalCovariance.IsConformalBijection j.liftMap H (points j.dom) := ⟨hL.diff, hL.maps, hL.inj.mono h0, hL.surj⟩
  have hi := (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hc).1.continuousOn
  have h1 : ϑ s ∈ points j.dom := hs ▸ hL.maps hw
  have h2 : ContinuousAt (fun t => pt ((ρ : ℂ)⁻¹ * Function.invFunOn j.liftMap H (ϑ t))) s := by
    have h3 : ContinuousAt (Function.invFunOn j.liftMap H) (ϑ s) := hi.continuousAt (ho.mem_nhds h1)
    exact OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (h3.comp hϑ.continuousAt))
  have h4 : Function.invFunOn j.liftMap H (ϑ s) = w := by rw [← hs]; exact (hL.inj.mono h0).leftInvOn_invFunOn hw
  have h5 : ∃ᶠ t in 𝓝 s, (∃ q : ℚ, (q : ℝ) = t) ∧ ϑ t ∈ points j.dom := by
    have h6 : ∃ᶠ t in 𝓝 s, t ∈ range ((↑) : ℚ → ℝ) := mem_closure_iff_frequently.1 (Rat.isDenseEmbedding_coe_real.dense s)
    exact h6.and_eventually (hϑ.continuousAt.eventually (ho.mem_nhds h1))
  have h7 := hA.mem_of_frequently_of_tendsto (h5.mono fun t ⟨⟨q, hq⟩, ht⟩ => ?_) h2.tendsto
  · rwa [h4] at h7
  · have h8 : ϑ t ∈ j.liftMap '' H := hL.surj ht
    refine h q _ (Function.invFunOn_mem h8) ?_
    rw [Function.invFunOn_eq h8, hq]

theorem sh0 {U : Window} (h : Fld U) : shift h 0 = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, zero_mul, add_zero]

variable {x : WPField (sd (dual K)).r} {Tq : Set HField} {Gc : HField → Curve} {g : HField} {D : HitBook} {d : RoundCell} {c : ℝ} {V : Window} {i : ℕ} {n : ℤ}

theorem sd_A {k : ℝ} (hk : 0 < k) : (sd k).A = 0 := by
  have h1 := Real.sqrt_pos.2 hk
  have h2 := Real.mul_self_sqrt hk.le
  show (2 - k + fullTurn * 0 / lam k + 2) * lam k / fullTurn - chi k = 0
  unfold fullTurn chi QuantumZipper.chiC lam InteractingSLE.sleLambda
  have h3 := Real.pi_pos
  field_simp
  nlinarith

/-- **The path of the angle in a chamber near the target.** -/
theorem cll (hK : 4 < K) (hTq : ∀ f e, f ∈ Tq → shift f e ∈ Tq → e = 0) (P : Pg K u Tq Gc θ x) (G : Grm u Z X (trn n (lo K x)) (trn n (up K x)) m b T T' κ)
    (E : Erl Z C T l e) (hf : Z.fits C d.f) (hpl : ∃ z ∈ H, ‖z‖ = 1 ∧ d.f (pt z) = pt (planeList i))
    (hL : Lift H (localCoord ((d.projected u).chart u)) (d.projected u).arg) (htyp : d.coverField K u g ∈ Tq)
    (hV : ∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V) (hA : Agr (sd (dual K)).r (ctr u) c V (centeredOut (dual K) g) x.rep)
    (y1 : (wayG D K (coverDisk u ∘ d.f) (held θ) (d.coverField K u g)).Simple)
    (y2 : (wayG D K (coverDisk u ∘ d.f) (held θ) (d.coverField K u g)).start = pt 0)
    (y3 : (wayG D K (coverDisk u ∘ d.f) (held θ) (d.coverField K u g)).finish = pole)
    (y4 : (wayG D K (coverDisk u ∘ d.f) (held θ) (d.coverField K u g)).trace ⊆ closure half) :
    let Y := (wayG D K (coverDisk u ∘ d.f) (held θ) (d.coverField K u g)).map d.f
    Y.Simple ∧ Y.start = C.leave ∧ Y.finish = C.enter ∧ ∀ w ∈ H, ∀ s, Lc u d.f w = deck n (md K θ x s) → d.f (pt w) ∈ Y.trace := by
  intro Y
  have hcf : ContinuousOn d.f (closure half) := hf.1.1.1.2
  refine ⟨N9_3Fin.simple_map' ch_cpt y1 y4 hcf hf.1.2, ?_, ?_, fun w hw s hs => ?_⟩
  · rw [N6_4Fin.start_map_on y4 hcf, y2]; exact hf.1.1.2.1
  · rw [N6_4Fin.finish_map_on y4 hcf, y3]; exact hf.1.1.2.2
  obtain ⟨j₀, hj₀, hd₀⟩ := G.lens E hf
  have hback := comp_trn G.pr.la G.pr.lc (-n) hj₀.2.1
  have e0 : ∀ b : Passage, trn (-n) (trn n b) = b := fun b => by
    unfold trn; congr 1; funext t; show deck (-n) (deck n (b.pos t)) = _; rw [dkk, neg_add_cancel, dk0]
  rw [e0, e0] at hback
  obtain ⟨j, hj, hjs, hjd, hjK⟩ := P.lens _ hback
  have hdj : points (tl j n).dom = Lc u d.f '' H := by
    rw [tl_dom, hjd, image_image, ← hd₀]
    have : ∀ z, deck n (deck (-n) z) = z := fun z => by rw [dkk, add_neg_cancel, dk0]
    simp only [this, image_id']
  obtain ⟨ρ, hρ, hm'⟩ := G.mat E hf (tl_inc P.gd.two.lo P.gd.two.up hj.1 (hjd ▸ hjK) n) hdj
  have hm : ∀ z ∈ H, Lc u d.f z = deck n (j.liftMap (ρ * z)) := fun z hz => by rw [hm' z hz, tl_lift]
  have hdi : ∀ {z w : ℂ}, deck n z = deck n w → z = w := fun h => by simpa [deck] using h
  have hLj := P.gd.lift hj
  have hMj := Gd.mp P.gd hj
  obtain ⟨z, hz, hz1, hz2⟩ := hpl
  have hw' := dil_maps hρ hz
  have hn : ‖(ρ : ℂ) * z‖ = ρ := by rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hS : j.liftMap ((ρ : ℂ) * z) ∈ Sl u := by
    refine ⟨(-n, i), ?_⟩
    have h := hm z hz
    show deck (-n) (lg u (planeList i)) = _
    rw [show lg u (planeList i) = Lc u d.f z from by show _ = lg u (value (d.f (pt z))); rw [hz2]; rfl, h, dkk, neg_add_cancel, dk0]
  obtain ⟨⟨h1, h2⟩, h3⟩ := P.pln j hj hjs _ hw' hS
  rw [hn] at h1 h2 h3
  -- the field
  have hv' := N29_7Fin.valid_dil hρ hj.1.1
  have hlm : ∀ z ∈ H, Lc u d.f z = deck n ((dil j ρ).liftMap z) := fun z hz => by rw [N29_7Fin.liftMap_dil]; exact hm z hz
  have hMi : InjOn (dil j ρ).project H := (Gd.mp P.gd (occupied_dil hρ hj)).inj
  obtain ⟨n', hsec⟩ := N40_4Fin.sector_shift (sd (dual K)) x
  obtain ⟨e', he⟩ := fld_id (K := K) (p := sd (dual K)) (d := d) (u := u) (V := V) (g := g) (c := c) (c' := n' * (sd (dual K)).r) (x := x.rep) hv' hMi (sd_A (N42_3Fin.hK_dual hK).1) rfl rfl hL (fun z hz => by
      obtain ⟨-, -, -, h4⟩ := G.chr E.disk hf hz
      show value (coverOut u (d.f (pt z))) = _
      rw [h4, hlm z hz, N29_5Fin.exp_deck]; rfl)
    (fun z hz => by rw [← N29_5Fin.exp_deck n, ← hlm z hz]; exact hV _ (G.ear E hf hz)) hA
  rw [← hsec, dil_field hMj hρ] at he
  have he0 : e' = 0 := hTq _ _ h2 (he ▸ htyp)
  rw [he0, sh0] at he
  have hY : Y.trace = d.f '' (Gc (dilF ρ (j.field (sd (dual K)) 0 (sectorField (sd (dual K)) x)))).trace := by
    show (Curve.map _ _).trace = _
    rw [N54_1Fin.trace_map_on (hcf.mono y4), he, h1]
  rw [hY]
  refine ⟨pt w, ?_, rfl⟩
  have ho : IsOpen (points j.dom) := j.dom.isOpen
  have h5 := all_times hLj ho P.mid.lk.cont (N9_8.isClosed_trace _) h3 (dil_maps hρ hw) (hdi ((hm w hw).symm.trans hs))
  rwa [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hρ.ne'), one_mul] at h5

end IGBlueprint.Lib.N69_1Fin
