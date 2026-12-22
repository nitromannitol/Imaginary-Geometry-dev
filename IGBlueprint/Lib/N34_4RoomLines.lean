import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_2D

/-! The wall lines of a cell, `0 < k < 4`: one conic pair over one field, then the strip order
of 29.1 and 29.2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_3 IGBlueprint.Lib.N29_8
open IGBlueprint.Lib.N29_5 (StripData)

variable {Ω : Type} [MeasurableSpace Ω]

theorem band_parameters (k : ℝ) (hk : 0 < k) (hu : k < 4) :
    let p := Seed.flow k 0 0
    flowing k ∧ 0 < chi k ∧ p.r = period k := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r^2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  intro p
  have hs : Real.sqrt (r^2) = r := Real.sqrt_sq hr.le
  have hl : lam (r^2) = π / r := by
    show π / Real.sqrt (r^2) = π / r
    rw [hs]
  have hc : chi (r^2) = 2/r - r/2 := by
    show 2 / Real.sqrt (r^2) - Real.sqrt (r^2) / 2 = 2/r - r/2
    rw [hs]
  have hchi : 0 < 2/r - r/2 := by
    have h : 2/r - r/2 = (4 - r^2)/(2*r) := by
      field_simp
      ring
    rw [h]
    exact div_pos (by linarith) (by linarith)
  refine ⟨⟨hk, hu⟩, hc ▸ hchi, ?_⟩
  show (2 - r^2 + fullTurn*0/lam (r^2) + 2) * lam (r^2) = 2 * π * chi (r^2)
  rw [hl, hc]
  field_simp
  ring

/-- Both wall rays recentred at the origin over one translated field, for every `0 < k < 4`
(the proof of `N34_3.Center`). -/
theorem center_band (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let p := Seed.flow k 0 0
    ∃ H : Ω → PlaneField, ∃ γ : Ω → Fin 2 → Ray,
      conicPair p P ![π/2,3*π/2] H γ ∧
      ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
        (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
        (γ x 0).groundField p (H x) = moveField ⊤ z 0 (wallSection k L h x) := by
  intro p
  haveI := hp
  obtain ⟨hflow, hchi, hper⟩ := band_parameters k hk hu
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hrpos : 0 < p.r := N21_2.seed_r_pos hgood
  have hperp : p.r = period k := hper
  have hF : ∃ F, PlaneVersion p F := by
    refine (h28_3 k 0 0 hflow ?_).2.2.2.1
    linarith
  obtain ⟨F, hF⟩ := hF
  have hsl : RaySample (.plane p.r) p P z (π/2) h L := by
    rw [hperp]; exact hl.2.2
  have hsr : RaySample (.plane p.r) p P z (-π/2) h R := by
    rw [hperp]; exact hr.2.2
  have hA : PlaneTurn.AlignTurn p := PlaneTurn.alignTurn p hgood
  have hsr' : RaySample (.plane p.r) p P z (-π/2 + 2*π) h (fun x => Ray.addIndex (R x) 1) := by
    rw [hperp] at hsr ⊢
    exact PlaneTurn.raySample_turn hk hA hsr
  -- the translated field and its canonical representative
  let H₀ : Ω → PlaneField := fun x => moveField ⊤ z 0 (h x)
  let J : Ω → ℤ := fun x => -⌊(H₀ x) (unitTest ⊤) / p.r⌋
  let H : Ω → PlaneField := fun x => N21_2.canon p.r (H₀ x)
  have hHJ : ∀ x, H x = shift (moveField ⊤ z 0 (h x)) ((J x : ℝ) * p.r) := fun x => rfl
  have hHrep : ∀ x, (reduceField p.r (H x)).rep = H x := by
    intro x
    have e1 : reduceField p.r (H x) = reduceField p.r (H₀ x) := by
      rw [hHJ x, reduceField_shift_int]
    rw [e1, N21_2.rep_reduce hrpos]
  have hhm : AEMeasurable h P := by
    have h1 := hl.2.1
    exact h1.1
  set c : ℝ := π/2 * p.σ with hc
  have hsl' := hsl.2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true, ← hc] at hsl'
  obtain ⟨e, hlaw, -⟩ := hsl'
  let Y : Ω → WPField p.r := fun x => reduceField p.r (moveField ⊤ z c (h x))
  have hYm : AEMeasurable Y P := hlaw.1.snd
  have hYlaw : P.map Y = wpField p.r := by
    have h1 : (P.map (fun x => (e x, Y x))).map Prod.snd = P.map Y :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1
    rw [← h1, show P.map (fun x => (e x, Y x)) = entrance p from hlaw.2,
      N24_5.map_snd_entrance hgood]
  have hQY : ∀ x, reduceField p.r (H x) = (Y x).raise (-c) := by
    intro x
    change _ = (reduceField p.r (moveField ⊤ z c (h x))).raise (-c)
    rw [N29_1.modField_raise_reduce hrpos, hHJ x, reduceField_shift_int]
    have h1 := PlaneTurn.moveField_add z 0 c (h x)
    rw [zero_add] at h1
    rw [h1, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have hraise := N29_1.measurable_modField_raise hrpos (-c)
  have hQ : AEMeasurable (fun x => reduceField p.r (H x)) P :=
    (hraise.comp_aemeasurable hYm).congr (ae_of_all _ fun x => (hQY x).symm)
  have hQlaw : P.map (fun x => reduceField p.r (H x)) = wpField p.r := by
    rw [show (fun x => reduceField p.r (H x)) = (fun Z : WPField p.r => Z.raise (-c)) ∘ Y from
      funext hQY, ← AEMeasurable.map_map_of_aemeasurable hraise.aemeasurable hYm, hYlaw,
      N29_1.wpField_map_raise hgood]
  have hHm : AEMeasurable H P :=
    ((N21_2.measurable_rep hrpos).comp_aemeasurable hQ).congr (ae_of_all _ hHrep)
  have hHlaw : HasLawOn P H (Background.plane p.r).law := by
    refine ⟨hHm, ?_⟩
    rw [N28_3.plane_background_law hgood, ← hQlaw,
      AEMeasurable.map_map_of_aemeasurable (N21_2.measurable_rep hrpos).aemeasurable hQ]
    exact Measure.map_congr (ae_of_all _ fun x => (hHrep x).symm)
  obtain ⟨h0, S0, hS0, hread0⟩ := recenter hgood hF hsl J H hHJ hQ hQlaw hHrep
  obtain ⟨h1, S1, hS1, hread1⟩ := recenter hgood hF hsr' J H hHJ hQ hQlaw hHrep
  let γ : Ω → Fin 2 → Ray := fun x =>
    ![Ray.addIndex (L x) (J x), Ray.addIndex (Ray.addIndex (R x) 1) (J x)]
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hrpos⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hind : IndependentOver P H γ := by
    have hG : Measurable (fun g : PlaneField =>
        ![S0 (reduceField p.r g), S1 (reduceField p.r g)]) := by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact hS0.comp (N21_2.measurable_reduce _)
      · exact hS1.comp (N21_2.measurable_reduce _)
    refine independentOver_of_ae_comp hHm hG ?_
    filter_upwards [hread0, hread1] with x a b
    change ![_, _] = ![_, _]
    rw [a, b]
  refine ⟨H, γ, ⟨hfits, hp, hHlaw, ?_, hind⟩, ae_of_all _ fun x => ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨h0, ?_⟩
    have e3 : (3 * π / 2 : ℝ) = -π/2 + 2*π := by ring
    change RaySample (.plane p.r) p P 0 (3*π/2) H
      (fun x => Ray.addIndex (Ray.addIndex (R x) 1) (J x))
    rw [e3]
    exact h1
  · have hg : Ray.groundIndex (γ x 0) = Ray.groundIndex (L x) - J x := groundIndex_addIndex _ _
    refine ⟨?_, ?_, ?_⟩
    · unfold Ray.ground
      rw [hg]
      change Ray.addIndex (Ray.addIndex (L x) (J x)) _ = _
      rw [ray_addIndex_addIndex]
      congr 1
      ring
    · unfold Ray.companion
      rw [hg]
      change Ray.addIndex (Ray.addIndex (Ray.addIndex (R x) 1) (J x)) _ = _
      rw [ray_addIndex_addIndex, ray_addIndex_addIndex, ray_addIndex_addIndex]
      congr 1
      ring
    · have hw : wallSection k L h x = shift (h x) ((Ray.groundIndex (L x) : ℝ) * p.r) := rfl
      unfold Ray.groundField
      rw [hg, hw, moveField_zero_shift, hHJ x, N25_2Pin.shift_shift]
      have h2 := PlaneTurn.moveField_add z 0 ((Ray.groundIndex (L x) : ℝ) * p.r) (h x)
      rw [zero_add] at h2
      rw [h2]
      congr 1
      push_cast
      ring

/-- The two walls of a cell are proper simple lines, ordered as `CellLines` says. -/
theorem cellLines (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : type_of% @IGBlueprint.n28_3)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e, CellLines k (wallData L R x) e := by
  obtain ⟨hflow, hchi, hper⟩ := band_parameters k hk hu
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; exact hu
  obtain ⟨H, γ, hg, hid⟩ := center_band k P z h L R h28_3 hk hu hp hl hr
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) := by
    have hσ : p.σ = chi k := rfl
    have hr : p.r / p.σ = 2*π := by
      rw [hper, hσ, period, mul_div_assoc, div_self hchi.ne', mul_one]
    rw [hθ0, hθ1, hr]
    have := Real.pi_pos
    constructor <;> linarith
  have hσ := IGBlueprint.Lib.N29_2.seed_sigma_pos hgood hq
  obtain ⟨F, hF⟩ := IGBlueprint.Lib.N29_1.exists_planeVersion_of_good hgood hq
  have hn := IGBlueprint.Lib.N29_1.ae_no_sharedAny_of_all_contacts hgood hq hg hF (n24_4 p hgood).1
    (mul_pos hd.1 hσ) ((lt_div_iff₀ hσ).1 hd.2)
    (IGBlueprint.Lib.N29_1.ae_localRule_all_contacts hgood hq hg)
  have hpl := fun i => ae_sequence hgood hq hg i
  filter_upwards [hid, IGBlueprint.Lib.N29_1.ae_isLine' hgood hq hg,
    IGBlueprint.Lib.N29_2.ae_indexed_ordering hgood hq hg hd, hn, hpl 0, hpl 1]
    with x hix hline hb hno h0 h1
  obtain ⟨e0, n0, he0, hγ0⟩ := h0
  obtain ⟨e1, n1, he1, hγ1⟩ := h1
  have hs : StripData (sheets p (θ 0) (γ x 0) 0) (sheets p (θ 1) (γ x 1) 0)
      (sheets p (θ 0) (γ x 0) 1) := by
    refine ⟨hline 0 (θ 0) 0, hline 1 (θ 1) 0, hline 0 (θ 0) 1, ?_, hb, hno⟩
    funext t
    simp [sheets, Passage.logLine, deck, Function.comp]
  set g := (γ x 0).groundIndex with hgdef
  have hd1 : (wallData L R x).1 = (γ x 0).addIndex g := hix.1.symm
  have hd2 : (wallData L R x).2 = (γ x 1).addIndex (g - 1) := by
    have e : (γ x 1).addIndex g = Ray.addIndex ((L x).companion (R x)) 1 := hix.2.1
    have := congrArg (fun a => Ray.addIndex a (-1)) e
    simp only [ray_addIndex_addIndex] at this
    have hz : ∀ a : Ray, Ray.addIndex a 0 = a := fun a => by
      funext m
      show (a m).addIndex 0 = a m
      unfold PlaneRay.addIndex
      simp
    rw [show (1 : ℤ) + -1 = 0 by ring, hz] at this
    rw [show g - 1 = g + -1 by ring]
    exact this.symm
  have A0 := sheets_ground_pos (p := p) (θ := π/2) he0 hγ0 g 0
  have A1 := sheets_ground_pos (p := p) (θ := π/2) he0 hγ0 g 1
  have C := sheets_ground_pos (p := p) (θ := 3*π/2) he1 hγ1 g 0
  have B0 := sheets_ground_pos (p := p) (θ := -π/2) he1 hγ1 (g-1) 0
  have B1 := sheets_ground_pos (p := p) (θ := -π/2) he1 hγ1 (g-1) 1
  have hs' : StripData (sheets p (π/2) ((γ x 0).addIndex g) 0)
      (sheets p (3*π/2) ((γ x 1).addIndex g) 0) (sheets p (π/2) ((γ x 0).addIndex g) 1) :=
    strip_move hs g A0.1 A0.2 C.1 C.2 A1.1 A1.2
  rw [← hd1] at hs'
  rw [← hd2] at B0 B1
  set d := wallData L R x with hdd
  set a0 := sheets p (π/2) d.1 0 with ha0
  set a1 := sheets p (π/2) d.1 1 with ha1
  set c := sheets p (3*π/2) ((γ x 1).addIndex g) 0 with hc
  set b0 := sheets p (-π/2) d.2 0 with hb0
  set b1 := sheets p (-π/2) d.2 1 with hb1
  have h1pos : b1.pos = c.pos := by
    rw [B1.2, C.2]
    funext t
    show deck (g-1) (deck 1 (Ray.logPath ⊤ (γ x 1) t)) = deck g (deck 0 (Ray.logPath ⊤ (γ x 1) t))
    simp only [deck]
    push_cast
    ring
  have h0pos : b0.pos = fun t => c.pos t + ((-(2*π) : ℝ) : ℂ) * Complex.I := by
    rw [B0.2, C.2]
    funext t
    show deck (g-1) (deck 0 (Ray.logPath ⊤ (γ x 1) t)) =
      deck g (deck 0 (Ray.logPath ⊤ (γ x 1) t)) + ((-(2*π) : ℝ) : ℂ) * Complex.I
    simp only [deck, fullTurn]
    push_cast
    ring
  have ha0pos : a0.pos = fun t => a1.pos t + ((-(2*π) : ℝ) : ℂ) * Complex.I := by
    funext t
    show deck 0 (Ray.logPath ⊤ d.1 t) =
      deck 1 (Ray.logPath ⊤ d.1 t) + ((-(2*π) : ℝ) : ℂ) * Complex.I
    simp only [deck, fullTurn]
    push_cast
    ring
  have hdeck : N29_5.deckLine a0 1 = a1.pos := (N29_5.pos_eq_deckLine_one hs').symm
  have hdeckb : N29_5.deckLine b0 1 = b1.pos := by
    funext t
    show b0.pos t + ((2 * π * (1:ℤ) : ℝ) : ℂ) * Complex.I = b1.pos t
    rw [h1pos, h0pos]
    push_cast
    ring
  have la0 : a0.line := hs'.1
  have lc : c.line := hs'.2.1
  have lb1 : b1.line := by
    refine ⟨B1.1, ?_⟩
    rw [h1pos]
    exact lc.2
  have lb0 : b0.line := line_move (a := c) (k := -1) lc B0.1 (by
    rw [h0pos]
    funext t
    show c.pos t + ((-(2*π) : ℝ) : ℂ) * Complex.I = deck (-1) (c.pos t)
    simp only [deck, fullTurn]
    push_cast
    ring)
  have hab := N29_5.above_ab hs'
  have hbc := N29_5.above_bc hs'
  intro e
  cases e
  · show a0.line ∧ b1.line ∧ N29_1.Above a0.pos b1.pos ∧
      N29_1.Above b1.pos (N29_5.deckLine a0 1)
    rw [hdeck, h1pos]
    exact ⟨la0, lb1, hab, hbc⟩
  · show b0.line ∧ a0.line ∧ N29_1.Above b0.pos a0.pos ∧
      N29_1.Above a0.pos (N29_5.deckLine b0 1)
    rw [hdeckb, h1pos]
    refine ⟨lb0, la0, ?_, hab⟩
    rw [h0pos, ha0pos]
    exact N29_1.above_translate (-(2*π)) hbc

end IGBlueprint.Lib.N34_4
