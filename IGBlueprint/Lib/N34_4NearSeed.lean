import IGBlueprint.Lib.N34_4BandDefs

/-!
# The two rays of a seed of the room start in the same way

Piece D3 of `bandReading` (node 34.4): the exit path of the ray out of a small disc about its seed is read from the
field in a slightly larger disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N28_4Fin (sd cw Pr nf points_cw compact_cw exists_cw iso_of_prefix)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N32_1Fin (pth)

/-- Two fields which agree on `W` up to a multiple of the period have the same normalised parts seen from a point `u`
in every window carried into `W` by the translation to `u`. -/
theorem part_eq_of_sameOn {k : ℝ} (hk : flowing k) {W V : Window} {h₁ h₂ : PlaneField} (hW : SameOn k W h₁ h₂)
    {u : ℂ} (hV : ∀ v ∈ points V, v + u ∈ points W) (c : ℝ) :
    (nf (sd k).r u c h₂).part V = (nf (sd k).r u c h₁).part V := by
  obtain ⟨n, hn⟩ := hW
  have hr := N21_2.seed_r_pos (N28_4Fin.good hk)
  have hper : period k = (sd k).r := by
    have h1 : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk.1).ne'
    have h2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
    show 2 * π * chi k = (2 - k + fullTurn * 0 / lam k + 2) * lam k
    rw [mul_zero, zero_div]
    unfold lam chi InteractingSLE.sleLambda QuantumZipper.chiC
    field_simp
    nlinarith [h2]
  have key : restrictField V (moveField ⊤ u c h₂) =
      shift (restrictField V (moveField ⊤ u c h₁)) ((n : ℝ) * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    have e : ∀ h : PlaneField, restrictField V (moveField ⊤ u c h) φ =
        restrictField W h (N28_2Fin.bk u hV φ) + c * mass φ := by
      intro h
      have e2 : InteractingSLE.GFF.testIncl W ⊤ (N28_2Fin.bk u hV φ) =
          N28_2Fin.bk u (N28_4Fin.maps_top u) (InteractingSLE.GFF.testIncl V ⊤ φ) := by
        ext v
        rw [N28_2Fin.bk_apply]
        refine (congrFun (InteractingSLE.GFF.coe_testIncl le_top (N28_2Fin.bk u hV φ)) v).trans ?_
        exact (congrFun (InteractingSLE.GFF.coe_testIncl (U := V) (D := ⊤) le_top φ) (v - u)).symm
      have e3 : mass (InteractingSLE.GFF.testIncl V ⊤ φ) = mass φ := by
        unfold mass
        exact integral_congr_ae (ae_of_all _ fun v =>
          congrFun (InteractingSLE.GFF.coe_testIncl (U := V) (D := ⊤) le_top φ) v)
      rw [N25_2.restrictField_eq le_top, N25_2.restrictField_eq le_top,
        InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply,
        N28_2Fin.moveField_apply (N28_4Fin.maps_top u), e2, e3]
    rw [N25_2Pin.shift_apply, e h₂, e h₁, hn, N25_2Pin.shift_apply, N28_2Fin.mass_bk, hper]
    ring
  rw [N28_4Fin.part_nf hr, N28_4Fin.part_nf hr, key, N28_4Fin.reduce_shift_int]

variable {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ}
  {h₁ h₂ : PlaneField}

/-- D3. The two rays of a seed of the room start in the same way. -/
theorem near_seed (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂) (_hS : dyadicSeeds ⊤ ⊆ S)
    {W : Window} (hW : SameOn k W h₁ h₂) {u : ℂ} (hu : u ∈ S) (huW : u ∈ points W) :
    ∃ s t, PastEq (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t := by
  -- two small discs about `0` which the translation to `u` carries into `W`
  set O : Set ℂ := {v | v + u ∈ points W} with hO
  have hOo : IsOpen O := W.isOpen.preimage (continuous_id.add continuous_const)
  have h0O : ({0} : Set ℂ) ⊆ O := by
    rintro v rfl
    show (0 : ℂ) + u ∈ points W
    rwa [zero_add]
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw isCompact_singleton isConnected_singleton hOo h0O
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure hOo ha3
  have hPr : Pr (cw a) (cw b) := ⟨ha1 rfl, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩
  have hpart := part_eq_of_sameOn hk (V := cw b) hW (u := u) (fun v hv => hb3 (subset_closure hv))
    (π/2 * (sd k).σ)
  have h1 := A₁.read u hu a b hPr
  have h2 := A₂.read u hu a b hPr
  rw [hpart] at h2
  have hpath := h1.symm.trans h2
  have n₁ := A₁.world.nL u hu
  have n₂ := A₂.world.nL u hu
  have arc : ∀ {e : PlaneRay} (_ : N28_4Fin.Nice e) (s : ℝ), LocArc e.η s := fun n s =>
    N28_4Fin.LocArc.shiftBy ((n.ridge 0).arc s) 0 (Eventually.of_forall fun q => by simp [N28_4Fin.pos])
  obtain ⟨g, hg⟩ := iso_of_prefix (n₁.full.can.2 _).1 (n₂.full.can.2 _).1 (fun s _ => arc n₁ s)
    (fun s _ => arc n₂ s) hpath
  refine ⟨_, _, g, fun r => ?_⟩
  show N28_4Fin.pos (N32_1Fin.rays F (π/2) h₂ u) u (g r) = N28_4Fin.pos (N32_1Fin.rays F (π/2) h₁ u) u r
  unfold N28_4Fin.pos
  rw [hg r]

end IGBlueprint.Lib.N34_4
