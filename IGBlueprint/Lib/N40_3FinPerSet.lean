import IGBlueprint.Lib.N40_3FinPerSea
import IGBlueprint.Lib.N40_3FinRecHit

/-!
# Node 40.3: the reading after a landing, for a run: the main step

`run_seat`: for a run with the state `Φ.1` at a stop, almost surely the ray after the stop is read from its field in all
inlays with a given base point, if the state has the weight `v` at the tip and its other marks are not seen in the region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2
open IGBlueprint.Lib.N28_2P3 IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N22_1Fin (Leaves SamePast Adm StdAe Good)
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N28_1Fin (GoodPlane)

variable {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K v : ℝ} {E : Side} {V : Window} {l : Sheet} {D : Set ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {Φ : Ω → St × DiskPair} {b : Ω → PlaneRay}
  {h : Ω → PlaneField}

/-- What is known about the ray at the state `y` for one position of the pole. -/
structure Ste (p : Seed) (S : List (ℝ × ℤ)) (j : ℕ) (E : Side) (v : ℝ) (D : Set ℂ) (u : ℂ) (N : Nest) (r : ℝ) (y : St)
    (e : PlaneRay) : Prop where
  held : Held S j y e
  seen : Seen p y.2.2.2.2 e y.2.2.1 E v D
  gap : ∀ i, y.2.2.2.2.gap i ≠ r
  bas : Bas p D u N E r e y.2.2.1

theorem Ste.move {u : ℂ} {N : Nest} {r : ℝ} {y : St} {e e' : PlaneRay} (h : Ste p S j E v D u N r y e)
    (h' : Held S j y e') : Ste p S j E v D u N r y e' := by
  have h1 := N40_3Fin.Held.same h.held h'
  obtain ⟨h2, h3⟩ := held_two h.held h' p.ρ r E
  have hs := h.seen
  refine ⟨h', ⟨hs.sums, h'.gen _, h'.w, hs.tip, ?_, ?_⟩, h.gap, ?_⟩
  · rw [h1.X (mem_Iic.2 le_rfl)]; exact hs.X
  · rw [h2]; exact hs.off
  · unfold Bas; rw [h2, h3]; exact h.bas

/-- The tail is read in the inlays with the base point `u`. -/
def Rd (p : Seed) (l : Sheet) (V : Window) (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (v r : ℝ) (τ : ℝ) (b : PlaneRay)
    (h : PlaneField) : Prop :=
  ∀ (z : ℂ) (B : ℂ → ℂ) (β α : ℂ → ℝ), z ∈ seen D (b.trace τ) (opn p.ρ r E b τ) →
    phys (b.trace τ) (opn p.ρ r E b τ) z = u → Inlay N (seen D (b.trace τ) (opn p.ρ r E b τ)) z B β →
    Lift H (fun w => phys (b.trace τ) (opn p.ρ r E b τ) (B w)) α →
      ReadsIn p.q v E N B (fun w => phys (b.trace τ) (opn p.ρ r E b τ) (B w)) α
        (tail (opn p.ρ r E b τ) b τ (b.exitTime V)) (l.field (win D) p h)

theorem run_seat (hp : p.sector K) (hk : flowing p.q) (hs : N40_2Rep.Stage p S j θ) (hX : Dat p S j V J Φ b h)
    (hv : -2 < v) (hz : l.z = 0) (hD : IsOpen D) (hDV : D ⊆ points V) (hl : l.over (win D)) (u : ℂ) {N : Nest}
    (hN : N.valid) {r : ℝ} (hr : r ∈ Ioo 0 fullTurn) :
    ∀ᵐ x ∂J, Ste p S j E v D u N r (Φ x).1 (b x) → Rd p l V D u N E v r (Φ x).1.2.2.1 (b x) (h x) := by
  have hpD : points (win D) = D := hD.interior_eq
  have hoz : ∀ (e : PlaneRay) (τ : ℝ), 0 < (opn p.ρ r E e τ).z.im := fun _ _ => one_pos
  have hgd : ∀ᵐ x ∂J, b x ∈ Good := hX.ae.mono fun x hx =>
    ⟨(N20_0.continuous_of_generated hx.held.gen).1, N24_5.continuous_η_of_generated hx.held.gen, N28_1Fin.continuous_X hx.good⟩
  obtain ⟨κ, hκM, hκ, hfib⟩ := exists_fib hp hs hX.std hX.mΦ hX.nul
    (hX.ae.mono fun x hx => ⟨⟨b x, hx.held, N28_1Fin.continuous_X hx.good⟩, hx.cset⟩)
  -- the codes of the states with a ray
  let T : Set Sc := {c | ∃ e, Ste p S j E v D u N r (sd S c) e}
  choose e he using fun t : T => t.2
  have my : Measurable fun t : T => sd S t.1 := measurable_sd.comp measurable_subtype_coe
  obtain ⟨f, hf, hfe, hfV⟩ := exists_physS (r := r) p.ρ E hD my fun t => (he t).held
  let W : T → Set ℂ := fun t => seen D ((e t).trace (sd S t.1).2.2.1) (opn p.ρ r E (e t) (sd S t.1).2.2.1)
  have hHl : ∀ t, N24_3Fin.Hull ((e t).trace (sd S t.1).2.2.1) := fun t => N24_3Fin.hull_trace ((he t).held.gen _) le_rfl
  have hfE : ∀ (t : T) (w : ℂ), w ∈ W t →
      f (t, w) = phys ((e t).trace (sd S t.1).2.2.1) (opn p.ρ r E (e t) (sd S t.1).2.2.1) w := fun t w hw => hfe t w hw.1
  have hinj : ∀ t : T, InjOn (phys ((e t).trace (sd S t.1).2.2.1) (opn p.ρ r E (e t) (sd S t.1).2.2.1))
      (Hp (opn p.ρ r E (e t) (sd S t.1).2.2.1)) := fun t => phys_injOn (hHl t) (hoz _ _)
  have hop : ∀ t : T, IsOpen (W t) := fun t =>
    (phys_cont (hHl t) (hoz _ _)).isOpen_inter_preimage (isOpen_Hp _) hD
  have hdiff : ∀ t : T, DifferentiableOn ℂ (phys ((e t).trace (sd S t.1).2.2.1) (opn p.ρ r E (e t) (sd S t.1).2.2.1))
      (Hp (opn p.ρ r E (e t) (sd S t.1).2.2.1)) := fun t => phys_diff (hHl t) (hoz _ _)
  have mE : AEMeasurable (fun x => (b x).exitTime V) J := by
    refine ((N22_1Fin.measurable_onGood (f := fun e => e.exitTime V) (N22_1Fin.measurable_exitTime V)).comp_aemeasurable hX.mb).congr ?_
    filter_upwards [hgd] with x hx
    exact N22_1Fin.onGood_eq hx
  have hsd : ∀ᵐ x ∂J, sd S (sc (Φ x).1) = st0 (Φ x).1 := hX.ae.mono fun x hx =>
    sd_sc hx.held (N28_1Fin.continuous_X hx.good)
  -- another ray of the state
  have hot : ∀ (t : T) (e' : PlaneRay), Held S j (sd S t.1) e' →
      W t = seen D (e'.trace (sd S t.1).2.2.1) (opn p.ρ r E e' (sd S t.1).2.2.1) ∧
        ∀ w ∈ W t, f (t, w) = phys (e'.trace (sd S t.1).2.2.1) (opn p.ρ r E e' (sd S t.1).2.2.1) w := fun t e' h' => by
    obtain ⟨h1, h2⟩ := held_two (he t).held h' p.ρ r E
    rw [h1, h2]
    exact ⟨rfl, hfE t⟩
  have hmain := meas_goal (k := p.q) (J := J) (y := fun x => sc (Φ x).1) (K := κ) (O := win D)
    (h := fun x => l.field (win D) p (h x))
    (c := fun x => tail (opn p.ρ r E (b x) (Φ x).1.2.2.1) (b x) (Φ x).1.2.2.1 ((b x).exitTime V)) (m := v) E (N := N)
    (T := T) (V := W) (f := f) (C := {q | q.2 ∈ W q.1 ∧ f q = u})
    hk hv hN hX.std (measurable_sc.comp hX.mΦ.fst).aemeasurable hκ
    (hfib.mono fun x hx => ⟨inferInstance, hx.1⟩)
    (((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField le_top)).comp_aemeasurable hX.mh)
    (tail_meas hX.mb hgd hX.mΦ.fst.snd.snd.fst.aemeasurable mE (hX.ae.mono fun x hx => hx.lt.le)
      (hX.ae.mono fun x hx => hx.held.gen _) E p.ρ)
    (hX.ae.mono fun x hx => tail_geom (hx.held.gen _) le_rfl hx.lt.le hr) hf
    (fun t => ⟨hop t, fun w hw => hw.1.1, ((hdiff t).mono fun w hw => hw.1).congr fun w hw => hfE t w hw,
      fun a ha b hb hab => hinj t ha.1 hb.1 (by
        have hab' : f (t, a) = f (t, b) := hab
        rwa [hfE t a ha, hfE t b hb] at hab'),
      fun a ha => by
        show f (t, a) ∈ points (win D)
        rw [hfE t a ha, hpD]; exact ha.2⟩)
    hfV (hfV.inter (hf (measurableSet_singleton u)))
    (fun t a a' h1 h2 => hinj t h1.1.1 h2.1.1 (by
      have h3 : f (t, a) = f (t, a') := h1.2.trans h2.2.symm
      rwa [hfE t a h1.1, hfE t a' h2.1] at h3)) ?_
  · filter_upwards [hmain, hX.ae, hsd] with x hx a1 a2 hS z B β α h1 h2 hI hα
    have hSt : Ste p S j E v D u N r (sd S (sc (Φ x).1)) (b x) := by
      rw [a2]; exact ⟨N40_3Fin.Held.st0 hS.held, hS.seen, hS.gap, hS.bas⟩
    set t : T := ⟨sc (Φ x).1, b x, hSt⟩ with ht
    obtain ⟨b1, b2⟩ := hot t (b x) hSt.held
    have hτ : (sd S t.1).2.2.1 = (Φ x).1.2.2.1 := rfl
    rw [hτ] at b1 b2
    have hBV : MapsTo B H (W t) := fun w hw => by
      rw [b1]; exact connectedComponentIn_subset _ _ (hI.bij.mapsTo hw)
    have hz1 : z ∈ W t := by rw [b1]; exact h1
    have he' : EqOn (fun w => f (t, B w)) (fun w => phys ((b x).trace (Φ x).1.2.2.1) (opn p.ρ r E (b x) (Φ x).1.2.2.1) (B w)) H :=
      fun w hw => b2 _ (hBV hw)
    have hI' : Inlay N (W t) z B β := by rw [b1]; exact hI
    refine ReadsIn.congr hN (eqOn_refl _ _) he' (((hdiff t).comp hI'.holo fun w hw => (hBV hw).1).congr fun w hw => hfE t _ (hBV hw))
      (fun a ha c hc hab => ?_) (fun w hw => ?_) (lift_congr hα he'.symm) hα
      (hx t.2 z ⟨hz1, (b2 z hz1).trans h2⟩ B β α hI' (lift_congr hα he'.symm))
    · have hab' : f (t, B a) = f (t, B c) := hab
      rw [hfE t _ (hBV ha), hfE t _ (hBV hc)] at hab'
      exact hI.bij.injOn ha hc (hinj t (hBV ha).1 (hBV hc).1 hab')
    · show f (t, B w) ∈ points (win D)
      rw [hfE t _ (hBV hw), hpD]; exact (hBV hw).2
  · filter_upwards [hfib, N27_1Fin.fibre_ae hκ (hX.ae.and hsd), hX.ae, hsd] with x ⟨a1, a2⟩ a3 a4 a5 ht
    set t : T := ⟨sc (Φ x).1, ht⟩ with htd
    have h1 : Ste p S j E v D u N r (st0 (Φ x).1) (e t) := by rw [← a5]; exact he t
    have h2 : Ste p S j E v D u N r (Φ x).1 (b x) :=
      Ste.move ⟨N40_3Fin.Held.of_st0 h1.held, h1.seen, h1.gap, h1.bas⟩ a4.held
    have h3 : Held S j (sd S t.1) (b x) := by
      show Held S j (sd S (sc (Φ x).1)) (b x)
      rw [a5]; exact N40_3Fin.Held.st0 a4.held
    obtain ⟨b1, b2⟩ := hot t (b x) h3
    have hτ : (sd S t.1).2.2.1 = (Φ x).1.2.2.1 := rfl
    rw [hτ] at b1 b2
    have h4 := fibre_land hp.2.2.1 hk h2.seen hz hD hDV hl u hN hr h2.gap
      (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hp.2.2.1.1)
    have h5 := a2 _ (h4.mono fun d hd => not_not.2 hd)
    filter_upwards [h5, a1, a3] with x' c1 c2 ⟨c3, c4⟩ z hz' B β α hI hα
    have hst : st0 (Φ x').1 = st0 (Φ x).1 := by rw [← c4, ← a5, c2]
    have hτ' : (Φ x').1.2.2.1 = (Φ x).1.2.2.1 := by
      have h9 := congrArg (fun y : St => y.2.2.1) hst
      exact h9
    have hh : Held S j (Φ x').1 (b x) := N40_3Fin.Held.of_st0 (by rw [hst]; exact N40_3Fin.Held.st0 a4.held)
    have hc := c3.cnt (b x) hh
    have hlt := c3.lt
    obtain ⟨-, hop'⟩ := held_two hh c3.held p.ρ r E
    rw [hτ'] at hc hlt hop'
    have hBV : MapsTo B H (W t) := fun w hw => connectedComponentIn_subset _ _ (hI.bij.mapsTo hw)
    have he' : EqOn (fun w => f (t, B w)) (fun w => phys ((b x).trace (Φ x).1.2.2.1) (opn p.ρ r E (b x) (Φ x).1.2.2.1) (B w)) H :=
      fun w hw => b2 _ (hBV hw)
    have hBI : B Complex.I = z := hI.base
    have hI' : Inlay N (seen D ((b x).trace (Φ x).1.2.2.1) (opn p.ρ r E (b x) (Φ x).1.2.2.1)) (B Complex.I) B β := by
      rw [hBI, ← b1]; exact hI
    have hu' : phys ((b x).trace (Φ x).1.2.2.1) (opn p.ρ r E (b x) (Φ x).1.2.2.1) (B Complex.I) = u := by
      rw [hBI, ← b2 z hz'.1]; exact hz'.2
    have h6 := not_not.1 c1 (b x') (h x') hc c3.lv c3.adm hlt B β
      (fun w => phys ((b x).trace (Φ x).1.2.2.1) (opn p.ρ r E (b x) (Φ x).1.2.2.1) (B w)) α hI' hu'
      (fun w hw => ⟨(h2.bas _ B β hI' hu' w hw).1, rfl, (h2.bas _ B β hI' hu' w hw).2⟩) (lift_congr hα he')
    show ReadsIn p.q v E N B (fun w => f (t, B w)) α (tail (opn p.ρ r E (b x') (Φ x').1.2.2.1) (b x') (Φ x').1.2.2.1
      ((b x').exitTime V)) (l.field (win D) p (h x'))
    rw [hτ', hop']
    refine ReadsIn.congr hN (eqOn_refl _ _) he'.symm ?_ (fun a ha c hc hab => ?_) (fun w hw => ?_) (lift_congr hα he') hα h6
    · exact ((hdiff t).comp hI.holo fun w hw => (hBV hw).1).congr fun w hw => (he' hw).symm.trans (hfE t _ (hBV hw))
    · refine hI.bij.injOn ha hc (hinj t (hBV ha).1 (hBV hc).1 ?_)
      rw [← hfE t _ (hBV ha), ← hfE t _ (hBV hc)]
      exact (he' ha).trans (hab.trans (he' hc).symm)
    · have h7 := (hBV hw).2
      rw [hpD]
      show phys _ _ (B w) ∈ D
      rw [← b2 _ (hBV hw), hfE t _ (hBV hw)]; exact h7

end IGBlueprint.Lib.N40_3Fin
