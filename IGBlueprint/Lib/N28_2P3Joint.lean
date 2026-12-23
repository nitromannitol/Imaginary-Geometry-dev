import IGBlueprint.Lib.N28_2P3Trf
import IGBlueprint.Lib.N28_2P3Rem
import IGBlueprint.Lib.N28_2P3Fib
import IGBlueprint.Lib.N28_2P3Mea
import IGBlueprint.Lib.N28_2P3Nes
import IGBlueprint.Lib.N28_2P3Opn

/-!
# Node 28.2, piece P3: one stopped ray

`joint_seat`: for the exit law and a stop, the reading function reads the curve of the ray after the stop in the
half-plane, for every inlay at the base point. `joint_land`: at the first return after `q'` to the past at `q` a landing is
read by the reading function.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N22_1Fin (StdAe Adm Good)
open IGBlueprint.Lib.N27_3K2 (GoodR)

/-! ### One stopped ray -/

theorem phys_diff {K : Set ℂ} (hK : N24_3Fin.Hull K) {o : Opening} (hz : 0 < o.z.im) :
    DifferentiableOn ℂ (phys K o) (Hp o) := by
  refine hK.F_diff.comp (fun w hw => ?_) fun w hw => f_punc hz hw
  have h1 : w - star o.z ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    have h3 : 0 < w.im := hw.1
    simp at h2
    linarith
  have h4 : DifferentiableAt ℂ (fun w => o.poleImage * (w - o.z) / (w - star o.z)) w := by
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) h1
  exact h4.differentiableWithinAt

/-- The statement at the first return after `q'` to the past at `q`. -/
def LandRel (k : ℝ) (p : Seed) (l : Sheet) (V : Window) (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (q q' : ℚ)
    {W : Window} (f : Fld W) (e : PlaneRay) : Prop :=
  let τ := ret V q q' e
  τ < e.exitTime V → (∃ q₁ < τ, e.η τ ∈ e.trace q₁ ∧ ∀ v ∈ Ioo q₁ τ, e.η v ∉ e.trace q₁) →
    ∀ (χ : ℂ → ℂ) (α : ℂ → ℝ), Lands D (e.trace τ) u N E e.η τ χ → Lift H χ α →
      ∃ τ' ∈ Ioc τ (e.exitTime V), LandRead k N E χ α (l.field (win D) p f) e.η τ τ'

theorem opn_past {e e' : PlaneRay} {τ : ℝ} (h : e.absolute τ = e'.absolute τ) (ρ r : ℝ) (s : Side) :
    opn ρ r s e τ = opn ρ r s e' τ := by
  have h2 : e.U τ = e'.U τ := by
    have := congrFun (congrArg PlaneRay.U h) τ
    simpa [PlaneRay.absolute] using this
  have h3 : e.X τ = e'.X τ := by
    have := congrFun (congrArg PlaneRay.X h) τ
    simpa [PlaneRay.absolute] using this
  unfold opn PlaneRay.lifted PlaneRay.V
  rw [h2, h3]

theorem absolute_twice (e : PlaneRay) (τ : ℝ) : (e.absolute τ).absolute τ = e.absolute τ := by
  unfold PlaneRay.absolute
  congr 1 <;> (funext t; simp [Function.comp])

/-- The pasts at which the reading in the fibres is possible. -/
def Seats (p : Seed) (V : Window) (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (r : ℝ) : Set Rcd :=
  {y | y ∈ GoodR ∧ y.2.geometricTo y.1 ∧ y.2.X y.1 = E.select 0 fullTurn ∧ y.2.η y.1 ∈ points V ∧
    ∀ (z : ℂ) (B : ℂ → ℂ) (β : ℂ → ℝ), Inlay N (seen D (y.2.trace y.1) (opn p.ρ r E y.2 y.1)) z B β →
      phys (y.2.trace y.1) (opn p.ρ r E y.2 y.1) z = u → ∀ w ∈ Hb N.outer, B w ≠ seat r ∧
        phys (y.2.trace y.1) (opn p.ρ r E y.2 y.1) (B w) ∈ D}

section Joint

variable {k : ℝ} (hk : flowing k) (R : Rest)
  {p : Seed} (hp : p.good) (hpk : p.q = k) {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U)
  {l : Sheet} (hz : l.z = 0) {D : Set ℂ} (hD : IsOpen D) (hb : Bornology.IsBounded D) (hDV : D ⊆ points V)
  (hl : l.over (win D)) (u : ℂ) {N : Nest} (hN : N.valid) {A : Cap} (hA : (reouter N A).valid)
  (hAN : closure (points A.inside) ⊆ Hb N.outer) (E : Side) (q q' : ℚ)

/-- What holds for one rational position of the pole. -/
def SeatRead (k : ℝ) (p : Seed) (l : Sheet) (V : Window) (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (r : ℝ)
    (T : PlaneRay → ℝ) (x : ExitPair U) (e : PlaneRay) : Prop :=
  let τ := T e
  let o := opn p.ρ r E e τ
  ∀ (z : ℂ) (B : ℂ → ℂ) (β α : ℂ → ℝ), z ∈ seen D (e.trace τ) o → phys (e.trace τ) o z = u →
    Inlay N (seen D (e.trace τ) o) z B β → Lift H (fun w => phys (e.trace τ) o (B w)) α →
      ReadsIn k p.ρ E N B (fun w => phys (e.trace τ) o (B w)) α (tail (opn p.ρ r E x.1 (T x.1)) x.1 (T x.1) (x.1.exitTime V))
        (l.field (win D) p x.2)

include hk R hp hpk hU hV hz hD hDV hl in
theorem joint_seat {T : PlaneRay → ℝ} (hN : N.valid) (hT : exitStop V (exitJoint p m V U) T) {r : ℝ}
    (hr : r ∈ Ioo 0 fullTurn) : ∀ᵐ x ∂exitJoint p m V U, rcdAt T x.1 ∈ Seats p V D u N E r →
      SeatRead k p l V D u N E r T x x.1 := by
  have hρ : -2 < p.ρ := hp.2
  have hoz : ∀ (e : PlaneRay) (τ : ℝ), 0 < (opn p.ρ r E e τ).z.im := fun _ _ => one_pos
  have hpD : points (win D) = D := hD.interior_eq
  have hVU : points V ⊆ points U := subset_closure.trans hV.2.2.2
  have hDU : win D ≤ U := fun w hw => hVU (hDV (hpD.le hw))
  obtain ⟨hprob, hstd, hadm, hm, K, hK, hKx⟩ := N27_5FinHR.own_stop' hp hU hV hT
  have hadm' : ∀ᵐ x ∂exitJoint p m V U, Adm p V x.1 := hadm.mono fun x h => h.1
  obtain ⟨f, hf, hfe, hfV⟩ := R.phys (ρ := p.ρ) hr E hD (T := Seats p V D u N E r) fun y hy => ⟨hy.1, hy.2.1⟩
  have hfE : ∀ (t : Seats p V D u N E r) (w : ℂ), w ∈ seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1) →
      f (t, w) = phys (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1) w := fun t w hw => hfe t w hw.1
  have hinj : ∀ t : Seats p V D u N E r, InjOn (phys (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1))
      (Hp (opn p.ρ r E t.1.2 t.1.1)) := fun t => phys_injOn (N24_3Fin.hull_trace t.2.2.1 le_rfl) (hoz _ _)
  have hop : ∀ t : Seats p V D u N E r, IsOpen (seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1)) := fun t =>
    (phys_cont (N24_3Fin.hull_trace t.2.2.1 le_rfl) (hoz _ _)).isOpen_inter_preimage (isOpen_Hp _) hD
  have hdiff : ∀ t : Seats p V D u N E r, DifferentiableOn ℂ (phys (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1))
      (Hp (opn p.ρ r E t.1.2 t.1.1)) := fun t => phys_diff (N24_3Fin.hull_trace t.2.2.1 le_rfl) (hoz _ _)
  have hmain := meas_goal (k := k) (J := exitJoint p m V U) (y := fun x => rcdAt T x.1) (K := K) (O := win D)
    (h := fun x => l.field (win D) p x.2)
    (c := fun x => tail (opn p.ρ r E x.1 (T x.1)) x.1 (T x.1) (x.1.exitTime V)) (m := p.ρ) E (N := N)
    (T := Seats p V D u N E r) (V := fun t => seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1)) (f := f)
    (C := {q | q.2 ∈ seen D (q.1.1.2.trace q.1.1.1) (opn p.ρ r E q.1.1.2 q.1.1.1) ∧ f q = u})
    hk hρ hN hstd hm hK (hKx.mono fun x hx => ⟨hx.1, hx.2.1.mono fun x' h => h.1⟩)
    (((N25_2.measurable_add_fld _).comp (N25_2.measurable_restrictField hDU)).comp measurable_snd).aemeasurable
    (R.tail hadm' hT hr E)
    (hadm.mono fun x hx => tail_geom hx.1.2.1.1 le_rfl hx.2 hr) hf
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
  · filter_upwards [hmain] with x hx ht z B β α h1 h2 hI hα
    have e1 : (rcdAt T x.1).2.trace (rcdAt T x.1).1 = x.1.trace (T x.1) := trace_absolute _ _
    have e2 : opn p.ρ r E (rcdAt T x.1).2 (rcdAt T x.1).1 = opn p.ρ r E x.1 (T x.1) :=
      opn_past (absolute_twice _ _) _ _ _
    set t : Seats p V D u N E r := ⟨rcdAt T x.1, ht⟩ with htd
    have h1' : z ∈ seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1) := by
      show z ∈ seen D ((rcdAt T x.1).2.trace (rcdAt T x.1).1) (opn p.ρ r E (rcdAt T x.1).2 (rcdAt T x.1).1)
      rw [e1, e2]; exact h1
    have hI' : Inlay N (seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1)) z B β := by
      show Inlay N (seen D ((rcdAt T x.1).2.trace (rcdAt T x.1).1) (opn p.ρ r E (rcdAt T x.1).2 (rcdAt T x.1).1)) z B β
      rw [e1, e2]; exact hI
    have hBV : MapsTo B H (seen D (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1))) := fun w hw =>
      connectedComponentIn_subset _ _ (hI.bij.mapsTo hw)
    have hBV' : MapsTo B H (seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1)) := fun w hw =>
      connectedComponentIn_subset _ _ (hI'.bij.mapsTo hw)
    have hfe' : ∀ w, w ∈ seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1) →
        f (t, w) = phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) w := fun w hw => by
      rw [hfE t w hw]
      show phys ((rcdAt T x.1).2.trace (rcdAt T x.1).1) (opn p.ρ r E (rcdAt T x.1).2 (rcdAt T x.1).1) w = _
      rw [e1, e2]
    have he : EqOn (fun w => f (t, B w)) (fun w => phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) (B w)) H :=
      fun w hw => hfe' _ (hBV' hw)
    have hdf : DifferentiableOn ℂ (fun w => f (t, B w)) H :=
      (((hdiff t).comp hI.holo fun w hw => (hBV' hw).1).congr fun w hw => hfE t _ (hBV' hw))
    refine ReadsIn.congr hN (eqOn_refl _ _) he hdf (fun a ha b hb hab => ?_) (fun w hw => ?_)
      (lift_congr hα he.symm) hα (hx ht z ⟨h1', (hfe' z h1').trans h2⟩ B β α hI' (lift_congr hα he.symm))
    · have hab' : f (t, B a) = f (t, B b) := hab
      rw [hfE t _ (hBV' ha), hfE t _ (hBV' hb)] at hab'
      exact hI.bij.injOn ha hb (hinj t (hBV' ha).1 (hBV' hb).1 hab')
    · show f (t, B w) ∈ points (win D)
      rw [hfE t _ (hBV' hw), hpD]; exact (hBV' hw).2
  · filter_upwards [hKx, hadm] with x ⟨hx1, hx2, hx3⟩ hx4 ht
    have e1 : (rcdAt T x.1).2.trace (rcdAt T x.1).1 = x.1.trace (T x.1) := trace_absolute _ _
    have e2 : opn p.ρ r E (rcdAt T x.1).2 (rcdAt T x.1).1 = opn p.ρ r E x.1 (T x.1) :=
      opn_past (absolute_twice _ _) _ _ _
    set t : Seats p V D u N E r := ⟨rcdAt T x.1, ht⟩ with htd
    by_cases hex : ∃ (z : ℂ) (B : ℂ → ℂ) (β α : ℂ → ℝ), (z ∈ seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1) ∧
        f (t, z) = u) ∧ Inlay N (seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1)) z B β ∧
        Lift H (fun w => f (t, B w)) α
    swap
    · exact ae_of_all _ fun x' z hz' B β α hI hα => absurd ⟨z, B, β, α, hz', hI, hα⟩ hex
    obtain ⟨z, B, β, α, ⟨h1, h2⟩, hI, hα⟩ := hex
    have hτE : x.1.X (T x.1) = E.select 0 fullTurn := by
      have h3 : x.1.X (min (T x.1) (T x.1)) = _ := ht.2.2.1
      rwa [min_self] at h3
    have hτV : x.1.η (T x.1) ∈ points V := by
      have h3 : x.1.η (min (T x.1) (T x.1)) ∈ points V := ht.2.2.2.1
      rwa [min_self] at h3
    have hzu : phys (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1) z = u := by rw [← hfE t z h1]; exact h2
    have hbase := ht.2.2.2.2 z B β hI hzu
    have hBI : B Complex.I = z := hI.base
    have hsub : seen D (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) ⊆ H := fun w hw => hw.1.1
    have hI1 : Inlay N (seen D (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1))) (B Complex.I) B β := by
      rw [hBI, ← e1, ← e2]; exact hI
    have hbase1 : ∀ w ∈ Hb N.outer, B w ≠ seat r ∧ phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) (B w) =
        phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) (B w) ∧
        phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) (B w) ∈ D := fun w hw => by
      have h3 := hbase w hw
      refine ⟨h3.1, rfl, ?_⟩
      rw [← e1, ← e2]; exact h3.2
    have hBV' : MapsTo B H (seen D (t.1.2.trace t.1.1) (opn p.ρ r E t.1.2 t.1.1)) := fun w hw =>
      connectedComponentIn_subset _ _ (hI.bij.mapsTo hw)
    have he : EqOn (fun w => f (t, B w)) (fun w => phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) (B w)) H :=
      fun w hw => by
        show f (t, B w) = _
        rw [hfE t _ (hBV' hw)]
        show phys ((rcdAt T x.1).2.trace (rcdAt T x.1).1) (opn p.ρ r E (rcdAt T x.1).2 (rcdAt T x.1).1) _ = _
        rw [e1, e2]
    obtain ⟨N', hN', hN1, hN2, hN3⟩ := nest_goal N _ _ B β hN hsub hI1
    obtain ⟨o1, o2, o3⟩ := open_goal p.ρ r E x.1 (T x.1) hρ hr hτE
    have hg : x.1.geometricTo (x.1.exitTime V) := hx4.1.2.1.1
    have hus : (opn p.ρ r E x.1 (T x.1)).usable N' := ⟨o1, hN', fun h3 => by
      obtain ⟨w, hw, hw'⟩ := hN1 h3
      exact (hbase1 w hw).1 hw'⟩
    have htest := hx3 (opn p.ρ r E x.1 (T x.1)) N' (by
        rw [← e2]; rfl) hus o2 (by
        intro w hw
        obtain ⟨w', hw', rfl⟩ := hN1 hw
        refine hDV ?_
        have h3 := (hbase1 w' hw').2.2
        show localCoord ((rcdAt T x.1).2.inv (rcdAt T x.1).1) ((opn p.ρ r E x.1 (T x.1)).f (B w')) ∈ D
        rw [show (rcdAt T x.1).2.inv (rcdAt T x.1).1 = x.1.inv (T x.1) from inv_absolute _ _, inv_eq hg hx4.2]
        exact h3)
    have hx2' : ∀ᵐ x' ∂K (rcdAt T x.1), T x'.1 = T x.1 ∧ x'.1.absolute (T x.1) = x.1.absolute (T x.1) ∧
        Adm p V x'.1 ∧ T x.1 < x'.1.exitTime V := by
      filter_upwards [hx2] with x' ⟨h3, h4, h5⟩
      have h6 : T x'.1 = T x.1 := congrArg Prod.fst h3
      have h7 : x'.1.absolute (T x'.1) = x.1.absolute (T x.1) := congrArg Prod.snd h3
      rw [h6] at h7 h5
      refine ⟨h6, h7, h4, lt_of_le_of_ne h5 fun h8 => ?_⟩
      have h9 : x'.1.η (T x.1) = x.1.η (T x.1) := by
        have := congrFun (congrArg PlaneRay.η h7) (T x.1)
        simpa [PlaneRay.absolute] using this
      refine h4.leaves.1 ?_
      rw [← h8, h9]; exact hτV
    have := hx1
    have hfin := fibre_goal (k := k) (U := U) (V := V) (O := win D) (p := p) (l := l) (κ := K (rcdAt T x.1)) (e := x.1)
      (T := x.1.exitTime V) (τ := T x.1) (r := r) (s := E) (D := D) (N := N) (N' := N') (G := B)
      (χ := fun w => phys (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1)) (B w)) (β := β) (α := α)
      hk hp hpk hz hl hDU hpD.ge hDV hg hx4.2 hr hτE (hx2'.mono fun x' h => h.2) hN hN' hI1 hbase1
      (lift_congr hα he) hN1 hN2 hN3 htest
    filter_upwards [hfin, hx2'] with x' y1 ⟨y2, y3, y4, y5⟩ z' hz' B' β' α' hI' hα'
    have hzz : z' = z := hinj t hz'.1.1 h1.1 (by
      have h3 : f (t, z') = f (t, z) := hz'.2.trans h2.symm
      rwa [hfE t z' hz'.1, hfE t z h1] at h3)
    rw [hzz] at hI'
    obtain ⟨b1, b2⟩ := inlay_unique hN (hop t) (fun w hw => hw.1.1) hI hI'
    have hK := N24_3Fin.hull_trace hg hx4.2
    have hBV : MapsTo B H (seen D (x.1.trace (T x.1)) (opn p.ρ r E x.1 (T x.1))) := fun w hw =>
      connectedComponentIn_subset _ _ (hI1.bij.mapsTo hw)
    have y6 := ReadsIn.congr (B' := B') (χ' := fun w => f (t, B' w)) (α' := α') hN b2
      (fun w hw => by
        show _ = f (t, B' w)
        rw [← b1 hw]; exact (he hw).symm)
      ((phys_diff hK (hoz _ _)).comp hI1.holo fun w hw => (hBV hw).1)
      (fun a ha b hb hab => hI.bij.injOn ha hb (phys_injOn hK (hoz _ _) (hBV ha).1 (hBV hb).1 hab))
      (fun w hw => by rw [hpD]; exact (hBV hw).2) (lift_congr hα he) hα' y1
    show ReadsIn k p.ρ E N B' (fun w => f (t, B' w)) α'
      (tail (opn p.ρ r E x'.1 (T x'.1)) x'.1 (T x'.1) (x'.1.exitTime V)) (l.field (win D) p x'.2)
    rw [y2, opn_past y3]
    exact y6


include hk R hp hpk hU hV hz hD hb hDV hl hN hA hAN in
/-- **The landing of one stopped ray.** -/
theorem joint_land : ∀ᵐ x ∂exitJoint p m V U, LandRel k p l V D u N E q q' x.2 x.1 := by
  have hq4 : p.q < 4 := hpk ▸ hk.2
  have hpD : points (win D) = D := hD.interior_eq
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec ((N22_1Fin.n22_1_of p U m hp hU).1 V hV).1.exists
  have : IsProbabilityMeasure (exitJoint p m V U) := hJ.1.1
  have hadm : ∀ᵐ x ∂exitJoint p m V U, Adm p V x.1 := N22_1Fin.ae_adm hJ
  have hT := R.stop hadm q q'
  have hall : ∀ᵐ x ∂exitJoint p m V U, ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 fullTurn →
      rcdAt (ret V q q') x.1 ∈ Seats p V D u (reouter N A) E r →
        SeatRead k p l V D u (reouter N A) E r (ret V q q') x x.1 := ae_all_iff.2 fun r => by
    by_cases hr : (r : ℝ) ∈ Ioo 0 fullTurn
    · exact (joint_seat hk R hp hpk hU hV hz hD hDV hl u E hA hT hr).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hr
  filter_upwards [hall, hadm, ae_side side_goal hp hq4 hU hV] with x h1 h2 h3
  unfold LandRel
  extract_lets τ
  intro hlt hret χ α hL hα
  have hg : x.1.geometricTo (x.1.exitTime V) := h2.2.1.1
  have hK := N24_3Fin.hull_trace hg hlt.le
  obtain ⟨r, hr, G, β, hI, hG⟩ := chart_goal x.1 _ τ p.ρ E D u N A E χ hg hlt hD hb hN hA hAN hL
  have hoz : 0 < (opn p.ρ r E x.1 τ).z.im := one_pos
  have hop : IsOpen (seen D (x.1.trace τ) (opn p.ρ r E x.1 τ)) :=
    (phys_cont hK hoz).isOpen_inter_preimage (isOpen_Hp _) hD
  have hGH : MapsTo G H (seen D (x.1.trace τ) (opn p.ρ r E x.1 τ)) := fun w hw =>
    connectedComponentIn_subset _ _ (hI.bij.mapsTo hw)
  have hAO : A.valid := hA.2.2.1
  have hflat : ∀ t ∈ Ioo A.l A.r, (t : ℂ) ∈ closure (points A.inside) := fun t ht =>
    N28_2P2.flat_mem_closure hAO (Ioo_subset_Icc_self ht)
  have hχD : ∀ w ∈ Hb A, χ w ∈ D := by
    rintro w (hw | ⟨t, ht, rfl⟩)
    · exact (connectedComponentIn_subset _ _ (hL.bij.mapsTo hw)).1
    · rcases hAN (hflat t ht) with h4 | ⟨t', ht', h4⟩
      · exact absurd (show 0 < ((t : ℝ) : ℂ).im from h4) (by simp)
      · rw [← h4]
        exact hL.maps (N28_2P2.flat_mem_closure hN.2.2.1 (Ioo_subset_Icc_self ht'))
  have hphI : phys (x.1.trace τ) (opn p.ρ r E x.1 τ) (G Complex.I) = u := by
    rw [(hG _ (Or.inl (by show 0 < Complex.I.im; simp))).2]; exact hL.base
  have e1 : (rcdAt (ret V q q') x.1).2.trace (rcdAt (ret V q q') x.1).1 = x.1.trace τ := trace_absolute _ _
  have e2 : opn p.ρ r E (rcdAt (ret V q q') x.1).2 (rcdAt (ret V q q') x.1).1 = opn p.ρ r E x.1 τ :=
    opn_past (absolute_twice _ _) _ _ _
  have hseat : rcdAt (ret V q q') x.1 ∈ Seats p V D u (reouter N A) E r := by
    refine ⟨N22_1Fin.good_absolute h2.good _, N30_1PastGeometry.geometricTo_absolute hg hlt.le, ?_, ?_, ?_⟩
    · show x.1.X (min τ τ) = _
      rw [min_self]; exact h3 τ hlt D u N E χ hret hD hN hL
    · show x.1.η (min τ τ) ∈ _
      rw [min_self]; exact h2.leaves.2 τ hlt
    · rw [e1, e2]
      intro z B β' hI' hzu w hw
      have hz' : z ∈ seen D (x.1.trace τ) (opn p.ρ r E x.1 τ) := by
        rw [← hI'.base]
        exact connectedComponentIn_subset _ _ (hI'.bij.mapsTo (by show 0 < Complex.I.im; simp))
      have hzG : z = G Complex.I := phys_injOn hK hoz hz'.1 (hGH (by show 0 < Complex.I.im; simp)).1 (hzu.trans hphI.symm)
      rw [hzG] at hI'
      obtain ⟨b1, b2⟩ := inlay_unique hA hop (fun w hw => hw.1.1) hI hI'
      have hBG : B w = G w := by
        rcases hw with hw | ⟨t, ht, rfl⟩
        · exact (b1 hw).symm
        · exact (b2 (hflat t ht)).symm
      rw [hBG, (hG w hw).2]
      exact ⟨(hG w hw).1, hχD w hw⟩
  have h5 := h1 r hr hseat (G Complex.I) G β α (hGH (by show 0 < Complex.I.im; simp)) hphI hI
    (lift_congr hα fun w hw => ((hG w (Or.inl hw)).2).symm)
  have h6 : ReadsIn k p.ρ E (reouter N A) G χ α (tail (opn p.ρ r E x.1 τ) x.1 τ (x.1.exitTime V))
      (l.field (win D) p x.2) :=
    ReadsIn.congr hA (eqOn_refl _ _) (fun w hw => (hG w (Or.inl hw)).2)
      ((phys_diff hK hoz).comp hI.holo fun w hw => (hGH hw).1)
      (fun a ha b hb hab => hI.bij.injOn ha hb (phys_injOn hK hoz (hGH ha).1 (hGH hb).1 hab))
      (fun w hw => by rw [hpD]; exact (hGH hw).2) (lift_congr hα fun w hw => ((hG w (Or.inl hw)).2).symm) hα h5
  obtain ⟨τ', h7, h8⟩ := R.ride (N := reouter N A) hg le_rfl hlt hr hA hp.2 hI hG h6
  exact ⟨τ', h7, landRead_reouter h8⟩

end Joint

end IGBlueprint.Lib.N28_2P3
