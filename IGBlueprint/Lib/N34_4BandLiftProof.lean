import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N32_3FinPa
import IGBlueprint.Lib.WindSwap
import IGBlueprint.Lib.N34_4RayWalls
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N29_1SharedArc
import IGBlueprint.Lib.N29_1ContactBase

/-!
# Node 34.4: the half contours lift into the band

The outward half contour from the mark lifts continuously, in logarithmic contour time, into
the closure of the region between the two walls of the incident pair. The past half is read
off the lemmas `past_lift` and `past_band` of node 32.3. The future half is the past half of
the reversed contour, in the world with the two ray families exchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N29_5
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full Thru Cell)
open IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

section Order

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {v : ℂ} {d : ℤ}

/-- Proper lines with the same lower side have the same trace. -/
theorem range_eq_of_down {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g)
    (h : downSet f = downSet g) : range f = range g := by
  have key : ∀ {f g : ℝ → ℂ}, ProperLine f → ProperLine g → downSet f = downSet g → range f ⊆ range g := by
    intro f g hf hg h p hp
    obtain ⟨-, -, -, hcov, -⟩ := hf.sides
    obtain ⟨hU, -, hdis, hcov', -⟩ := hg.sides
    have hcl : p ∈ closure (downSet g) := by rw [← h]; exact (hf.subset_closure_sides hp).2
    have h1 : p ∉ downSet g := fun hd => by
      have : p ∈ (range f)ᶜ := by rw [← hcov, h]; exact Or.inr hd
      exact this hp
    have h2 : p ∉ upSet g := fun hu => Set.disjoint_left.1 (hdis.closure_right hU) hu hcl
    by_contra h3
    have h4 : p ∈ upSet g ∪ downSet g := by rw [hcov']; exact h3
    exact h4.elim h2 h1
  exact Subset.antisymm (key hf hg h) (key hg hf h.symm)

/-- The lower sides of the second family increase with the deck index. -/
theorem down_mono {E E' : PlaneRay} (hd : Alt E E' d) {i j : ℤ} (hij : i ≤ j) :
    downSet (line E' i) ⊆ downSet (line E' j) := by
  induction j, hij using Int.leInduction with
  | base => exact Subset.rfl
  | succ n _ ih => exact ih.trans ((hd n).1.trans (hd n).2)

/-- **The strip number is the alternation number.** -/
theorem strip_index {E E' : PlaneRay} (hE : Nice E) (hE' : Nice E') (hd : Alt E E' d) {m m' : ℤ}
    (hab : downSet (line E m) ⊆ downSet (line E' (m' + 1)))
    (hbc : downSet (line E' (m' + 1)) ⊆ downSet (line E (m + 1)))
    (ne0 : range (line E m) ≠ range (line E' (m' + 1)))
    (ne1 : range (line E (m + 1)) ≠ range (line E' (m' + 1))) : m' = m - d := by
  rcases lt_trichotomy m' (m - d) with hlt | heq | hgt
  · have h1 : downSet (line E' (m' + 1)) ⊆ downSet (line E m) := by
      refine (down_mono hd (show m' + 1 ≤ m - d by omega)).trans ?_
      have := (hd (m - d)).1
      rwa [sub_add_cancel] at this
    exact (ne0 (range_eq_of_down (properLine hE m) (properLine hE' _) (hab.antisymm h1))).elim
  · exact heq
  · have h1 : downSet (line E (m + 1)) ⊆ downSet (line E' (m' + 1)) := by
      refine Subset.trans ?_ (down_mono hd (show m + 1 + 1 - d ≤ m' + 1 by omega))
      exact (sand (e := fun _ : ℂ => E) (e' := fun _ : ℂ => E') (v := 0) hd (m + 1)).1
    exact (ne1 (range_eq_of_down (properLine hE _) (properLine hE' _) (h1.antisymm hbc))).elim

end Order

section Reverse

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {u v : ℂ}

/-- The order of the second family is the reverse of that of the first. -/
theorem lt_swap (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) : Lt e' u v ↔ Lt e v u := by
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨fun h => (h.1 rfl).elim, fun h => (h.1 rfl).elim⟩
  have h1 := rightStep k e e' S W u hu v hv huv
  have h2 := (shiftStep k e' e S W.sw u hu v hv huv).2
  have h3 := antiStep k e e' S W u hu v hv huv
  have h4 : Idx e' 0 u v 0 ↔ ¬ Idx e' 0 u v 1 := by
    obtain ⟨i, hi, hun⟩ := h2
    constructor
    · intro h0 h1'
      exact absurd ((hun 0 h0).trans (hun 1 h1').symm) (by decide)
    · intro h1'
      fin_cases i
      · exact hi
      · exact (h1' hi).elim
  constructor
  · intro h
    have h5 : ¬ Lt e u v := fun hl => (h4.1 h.2) (h1.2 hl)
    exact not_not.1 fun hn => h5 (h3.2 hn)
  · intro h
    exact ⟨huv, h4.2 fun hi => h3.1 (h1.1 hi) h⟩

theorem cell_swap (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) {B : Set ℂ}
    (h : Cell (wlk e e' v u) B) : Cell (wlk e' e u v) B := by
  have J : ∀ {e e' : ℂ → PlaneRay} (W : World k e e' S) {a b : ℂ}, a ∈ S → b ∈ S → a ≠ b →
      ((cv e a).joinPath (cv e b)).start = pt a ∧ ((cv e a).joinPath (cv e b)).finish = pt b := by
    intro e e' W a b ha hb hab
    obtain ⟨s, t, hm⟩ := W.mL a ha b hb
    have := join_sub (W.ridge ha) (W.ridge hb) hab (W.neL a ha b hb hab) (W.neL b hb a ha hab.symm)
      isClosed_univ ⟨s, t, hm, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
    exact this.2
  set A := (cv e v).joinPath (cv e u) with hA
  set C := (cv e' u).joinPath (cv e' v) with hC
  have h1 : wlk e e' v u = A.join C := rfl
  have h2 : wlk e' e u v = C.join A := rfl
  have hAC : A.finish = C.start := by
    rw [(J W hv hu huv.symm).2, (J W.sw hu hv huv).1]
  have hCA : C.finish = A.start := by
    rw [(J W.sw hu hv huv).2, (J W hv hu huv.symm).1]
  have htr : (C.join A).finiteTrace = (A.join C).finiteTrace := by
    rw [Lib.N7_3Base.curve_finiteTrace_join hCA, Lib.N7_3Base.curve_finiteTrace_join hAC, union_comm]
  rw [h1] at h
  rw [h2]
  obtain ⟨hcl, hfr, hw⟩ := h
  refine ⟨hcl, htr ▸ hfr, fun w hwn => ?_⟩
  rw [htr] at hwn
  obtain ⟨hwi, hmem⟩ := hw w hwn
  have hsw : (C.join A).winds w ((A.join C).indexAt w) := Lib.WindSwap.winds_join_swap hAC hCA hwi
  have hex : (C.join A).winds w ((C.join A).indexAt w) := Classical.epsilon_spec ⟨_, hsw⟩
  have heq : (C.join A).indexAt w = (A.join C).indexAt w := winds_unique hex hsw
  exact ⟨hex, heq ▸ hmem⟩

/-- The contour run backwards. -/
def rcontour (c : Contour) : Contour := ⟨fun t => c.η (-t)⟩

theorem full_reverse (W : World k e e' S) (F : Full e e' S c T) :
    Full e' e S (rcontour c) (fun u => -T u) where
  thru :=
    { cont := F.thru.cont.comp continuous_neg
      dense := by
        have : (fun u => -T u) '' S = Homeomorph.neg ℝ '' (T '' S) := by
          rw [image_image]; rfl
        rw [this]
        exact (Homeomorph.neg ℝ).surjective.denseRange.dense_image (Homeomorph.neg ℝ).continuous F.thru.dense
      lt := fun u hu v hv => by
        rw [lt_swap W hu hv, F.thru.lt v hv u hu, neg_lt_neg_iff]
      val := fun u hu => by
        show c.η (- -T u) = u
        rw [neg_neg]; exact F.thru.val u hu }
  area := by
    obtain ⟨⟨hc, hb, ht⟩, hs, ha⟩ := F.area
    refine ⟨⟨hc.comp continuous_neg, ht.comp tendsto_neg_atBot_atTop, hb.comp tendsto_neg_atTop_atBot⟩,
      fun w => ?_, fun s t hst => ?_⟩
    · obtain ⟨t, ht⟩ := hs w
      exact ⟨-t, show c.η (- -t) = w by rw [neg_neg]; exact ht⟩
    · have : (rcontour c).interval s t = c.interval (-t) (-s) := by
        show (fun x => c.η (-x)) '' Icc s t = c.η '' Icc (-t) (-s)
        rw [← image_neg_Icc, image_image]
      rw [this, ha _ _ (neg_le_neg hst)]
      congr 1; ring
  zero := by simp [F.zero]
  once := fun u hu t ht => by
    have := F.once u hu (-t) ht
    linarith
  cell := fun u hu v hv h => by
    have hvu := (lt_swap W hu hv).1 h
    show Cell (wlk e' e u v) ((rcontour c).η '' Icc (-T u) (-T v))
    have h1 : (rcontour c).η '' Icc (-T u) (-T v) = c.η '' Icc (T v) (T u) := by
      show (fun x => c.η (-x)) '' Icc (-T u) (-T v) = _
      rw [← image_neg_Icc, image_image]
      simp
    rw [h1]
    exact cell_swap W hu hv h.1 (F.cell v hv u hu hvu)

end Reverse

section Side

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {c : Contour} {T : ℂ → ℝ} {v : ℂ} {d : ℤ}

/-- The past half of the contour lifts into the closure of any deck copy of the band. -/
theorem past_into (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S)
    (hd : Alt (e v) (e' v) d) (n : ℤ) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ t, Complex.exp (f t) + v = c.η (T v - Real.exp t)) ∧
      ∀ t, f t ∈ closure (Bnd e e' d n v) := by
  obtain ⟨b, hb, he, hu⟩ := past_lift W hS F hv
  have hcl := past_band W hS F hv hd hb hu
  refine ⟨fun t => b (-t) + turn n, (hb.comp continuous_neg).add continuous_const, fun t => ?_, fun t => ?_⟩
  · show Complex.exp (b (-t) + turn n) + v = _
    rw [exp_turn, he (-t)]
    unfold Lib.N32_3Fin.bk; rw [neg_neg]
  · have h1 : b (-t) ∈ closure (Bnd e e' d 0 v) := hcl ▸ subset_closure (mem_range_self _)
    rw [← bnd_shift W hv n]
    have h2 := (Homeomorph.addRight (turn n)).image_closure (Bnd e e' d 0 v)
    show b (-t) + turn n ∈ closure ((Homeomorph.addRight (turn n)) '' Bnd e e' d 0 v)
    rw [← h2]
    exact mem_image_of_mem _ h1

end Side

variable {Ω : Type} [MeasurableSpace Ω]

theorem band_lift (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e : Side, ∃ f : ℝ → ℂ, Continuous f ∧
      (∀ t, Complex.exp (f t) + z = (ordinaryContour k (h x)).η
        ((ordinaryContour k (h x)).through z + e.sign * Real.exp t)) ∧
      ∀ t, f t ∈ closure ((incidentPair k (wallData L R x) e).1.gapRegion
        (incidentPair k (wallData L R x) e).2) := by
  have hflow : flowing k := ⟨by linarith, hu⟩
  obtain ⟨H, γ, hg, hid⟩ := center_band k P z h L R (fun k α β hk ha => n28_3 k α β hk ha)
    (by linarith) hu hp hl hr
  have hstrip : ∀ᵐ x ∂P, StripData (sheets (Seed.flow k 0 0) (π / 2) (γ x 0).ground 0)
      (sheets (Seed.flow k 0 0) (3 * π / 2) ((γ x 0).companion (γ x 1)) 0)
      (sheets (Seed.flow k 0 0) (π / 2) (γ x 0).ground 1) := by
    obtain ⟨hchi, hper⟩ := flow_params k hflow.1 hflow.2
    have hd : (![π/2,3*π/2] : Fin 2 → ℝ) 1 - (![π/2,3*π/2] : Fin 2 → ℝ) 0 ∈
        Ioo 0 ((Seed.flow k 0 0).r/(Seed.flow k 0 0).σ) := by
      have e : (Seed.flow k 0 0).r/(Seed.flow k 0 0).σ = 2*π := by
        change (Seed.flow k 0 0).r / chi k = 2*π
        rw [hper, mul_div_assoc, div_self hchi.ne', mul_one]
      rw [e]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    filter_upwards [ae_strip_companion (Lib.PlaneTurn.flow_good hflow) hflow.2 hg hd] with x hs
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using hs
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hflow
  obtain ⟨L₀, -, hL, hLe⟩ := exists_sample (good hflow) hF z (π / 2)
  obtain ⟨R₀, -, hR, hRe⟩ := exists_sample (good hflow) hF z (-π / 2)
  have hP := isProb_plaw (good hflow)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hflow
  have smp : ∀ {θ : ℝ} {A : PlaneField → Ray}, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id A → Smp k z θ A := by
    intro θ A hA
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z θ id A := ⟨hb, id_law k, hA⟩
    rw [sd_r hflow] at this
    exact this
  have hl' : ordinarySample P (.plane (sd k).r) k z (π / 2) h L := by rw [sd_r hflow]; exact hl
  have hr' : ordinarySample P (.plane (sd k).r) k z (-π / 2) h R := by rw [sd_r hflow]; exact hr
  have hh : HasLawOn P h (plaw (sd k)) := hl'.2.1
  have eL : ∀ᵐ x ∂P, L₀ (h x) = L x := (sample_eq hF hLe hh hl'.2.2).mono fun _ h => h.symm
  have eR : ∀ᵐ x ∂P, R₀ (h x) = R x := (sample_eq hF hRe hh hr'.2.2).mono fun _ h => h.symm
  filter_upwards [ae_pull hh (good_ae hflow hF (smp hL) (smp hR)), eL, eR, hid, hstrip]
    with x G hL0 hR0 hi hs
  have W := G.world
  have hz : z ∈ seeds z := mem_insert _ _
  have hS : Dense (seeds z) := dense_dy.mono (dy_sub z)
  obtain ⟨j, hj⟩ := G.left
  obtain ⟨j', hj'⟩ := G.right
  obtain ⟨d, hd⟩ := W.alt z hz
  have nE := W.nL z hz
  have nE' := W.nR z hz
  set E := rays F (π / 2) (h x) with hEdef
  set E' := rays F (-π / 2) (h x) with hE'def
  set m := (L x).groundIndex + j with hm
  set m' := (L x).groundIndex + j' with hm'
  have hLx : L x = ((E z).addIndex j).sequence := hL0.symm.trans hj
  have hRx : R x = ((E' z).addIndex j').sequence := hR0.symm.trans hj'
  have deck_deck : ∀ (i i' : ℤ) (w : ℂ), deck i (deck i' w) = deck (i' + i) w := fun i i' w => by
    unfold deck; push_cast; ring
  have path : ∀ (E₀ : PlaneRay), Nice E₀ → ∀ (j i : ℤ) (t : ℝ),
      deck i (Ray.logPath ⊤ (E₀.addIndex j).sequence t) = line E₀ (j + i) t := by
    intro E₀ hE j i t
    rw [N29_1.logPath_sequence (logProps hE).toTipProps, deck_deck]
    rfl
  have hA : ∀ i : ℤ, (sheets (Seed.flow k 0 0) (π / 2) (L x).ground i).pos = line (E z) (m + i) := by
    intro i
    funext t
    show deck i (Ray.logPath ⊤ ((L x).addIndex (L x).groundIndex) t) = _
    rw [N27_1.TurnShift.logPath_addIndex, deck_deck]
    conv_lhs => arg 2; rw [hLx]
    rw [path _ nE]
    exact congrArg (fun n => line (E z) n t) (by omega)
  have hB : ∀ (θ : ℝ) (i : ℤ), (sheets (Seed.flow k 0 0) θ ((L x).companion (R x)) i).pos
      = line (E' z) (m' + i) := by
    intro θ i
    funext t
    show deck i (Ray.logPath ⊤ ((R x).addIndex (L x).groundIndex) t) = _
    rw [N27_1.TurnShift.logPath_addIndex, deck_deck]
    conv_lhs => arg 2; rw [hRx]
    rw [path _ nE']
    exact congrArg (fun n => line (E' z) n t) (by omega)
  rw [hi.1, hi.2.1] at hs
  set a := sheets (Seed.flow k 0 0) (π / 2) (L x).ground 0 with hadef
  set b := sheets (Seed.flow k 0 0) (3 * π / 2) (((L x).companion (R x)).addIndex 1) 0 with hbdef
  set c' := sheets (Seed.flow k 0 0) (π / 2) (L x).ground 1 with hcdef
  have ha : a.pos = line (E z) m := by rw [hadef, hA 0, add_zero]
  have hc' : c'.pos = line (E z) (m + 1) := by rw [hcdef, hA 1]
  have hbp : b.pos = line (E' z) (m' + 1) := by
    rw [← hB (3 * π / 2) 1]
    funext t
    show deck 0 (Ray.logPath ⊤ (((L x).companion (R x)).addIndex 1) t)
      = deck 1 (Ray.logPath ⊤ ((L x).companion (R x)) t)
    rw [N27_1.TurnShift.logPath_addIndex, deck_deck, add_zero]
  have pa := properLine_of_line hs.1
  have pb := properLine_of_line hs.2.1
  have pc := properLine_of_line hs.2.2.1
  have hab := Lib.N29_1.Above.down_subset pa pb (above_ab hs)
  have hbc := Lib.N29_1.Above.down_subset pb pc (above_bc hs)
  rw [ha, hbp] at hab
  rw [hbp, hc'] at hbc
  have ne0 : range (line (E z) m) ≠ range (line (E' z) (m' + 1)) := by
    intro he
    rw [← ha, ← hbp] at he
    exact hs.2.2.2.2.2 (Lib.N29_1.sharedAny_of_equal_ranges pa pb hs.1.1 hs.2.1.1 he)
  have ne1 : range (line (E z) (m + 1)) ≠ range (line (E' z) (m' + 1)) := by
    intro he
    set b₁ := sheets (Seed.flow k 0 0) (3 * π / 2) (((L x).companion (R x)).addIndex 1) (-1) with hb1
    have hb1p : b₁.pos = line (E' z) m' := by
      have : b₁.pos = (sheets (Seed.flow k 0 0) (3 * π / 2) ((L x).companion (R x)) 0).pos := by
        funext t
        show deck (-1) (Ray.logPath ⊤ (((L x).companion (R x)).addIndex 1) t)
          = deck 0 (Ray.logPath ⊤ ((L x).companion (R x)) t)
        rw [N27_1.TurnShift.logPath_addIndex, deck_deck, add_neg_cancel]
      rw [this, hB, add_zero]
    have hr1 : range a.pos = range b₁.pos := by
      have shift : ∀ (E₀ : PlaneRay), Nice E₀ → ∀ i : ℤ,
          range (line E₀ (i + 1)) = (fun w => w + turn 1) '' range (line E₀ i) := by
        intro E₀ hE i
        rw [← range_comp]
        congr 1
        funext t
        show deck (i + 1) _ = deck i _ + turn 1
        unfold deck turn; push_cast; ring
      rw [ha, hb1p]
      rw [shift _ nE, shift _ nE'] at he
      exact (Set.image_injective.2 (add_left_injective (turn 1))) he
    have pb1 : ProperLine b₁.pos := hb1p ▸ properLine nE' m'
    have h1 := Lib.N29_1.sharedAny_of_equal_ranges (z := 0) pa pb1 hs.1.1 hs.2.1.1 hr1
    have h2 := (Lib.N29_1.sharedAny_project_decks (p := Seed.flow k 0 0) (θ := π / 2) (φ := 3 * π / 2)
      (γ := (L x).ground) (δ := ((L x).companion (R x)).addIndex 1) 0 (-1)).1 h1
    exact hs.2.2.2.2.2 h2
  have hidx : m' = m - d := strip_index nE nE' hd hab hbc ne0 ne1
  intro e
  cases e with
  | left =>
    have e1 : (incidentPair k (wallData L R x) .left).1.gapRegion (incidentPair k (wallData L R x) .left).2
        = Bnd E E' d m z := by
      show upSet (sheets (Seed.flow k 0 0) (π / 2) (L x).ground 0).pos
          ∩ downSet (sheets (Seed.flow k 0 0) (-π / 2) ((L x).companion (R x)) 1).pos = _
      rw [hA, hB, add_zero, show m' + 1 = m + 1 - d by omega]
      rfl
    obtain ⟨f, hf, hfe, hfm⟩ := past_into W hS G.full hz hd m
    refine ⟨f, hf, fun t => ?_, fun t => e1 ▸ hfm t⟩
    rw [hfe t]
    show (ctr k (h x)).η _ = (ctr k (h x)).η _
    congr 1
    show (ctr k (h x)).through z - Real.exp t = (ctr k (h x)).through z + (-1) * Real.exp t
    ring
  | right =>
    have e1 : (incidentPair k (wallData L R x) .right).1.gapRegion (incidentPair k (wallData L R x) .right).2
        = Bnd E' E (1 - d) (m - d) z := by
      show upSet (sheets (Seed.flow k 0 0) (-π / 2) ((L x).companion (R x)) 0).pos
          ∩ downSet (sheets (Seed.flow k 0 0) (π / 2) (L x).ground 0).pos = _
      rw [hA, hB, add_zero, add_zero, hidx]
      show _ = upSet (line (E' z) (m - d)) ∩ downSet (line (E z) (m - d + 1 - (1 - d)))
      rw [show m - d + 1 - (1 - d) = m by ring]
    obtain ⟨f, hf, hfe, hfm⟩ := past_into W.sw hS (full_reverse W G.full) hz (alt_symm hd) (m - d)
    refine ⟨f, hf, fun t => ?_, fun t => e1 ▸ hfm t⟩
    rw [hfe t]
    show (ctr k (h x)).η (-(-(ctr k (h x)).through z - Real.exp t))
      = (ctr k (h x)).η ((ctr k (h x)).through z + 1 * Real.exp t)
    congr 1; ring

end IGBlueprint.Lib.N34_4
