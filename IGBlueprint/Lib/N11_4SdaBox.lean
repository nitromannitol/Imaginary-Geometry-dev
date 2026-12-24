import IGBlueprint.Lib.N11_4SdaDefs
import IGBlueprint.Lib.N11_4RdrRoot
import IGBlueprint.Lib.N11_4RnrTop
import IGBlueprint.Lib.N11_4SdaWka
import IGBlueprint.Lib.N11_4SdaWkr

/-! # Node 11.4, the walk side: the arrival at a boxed end

`arriveW`: the arrival comparison at `walk s` with the lower bound of the room lemma. `keyV`: the key is read from what is seen of the environment.
`box_strand`: the data of the arrival for one strand, from the parts 1 to 4 of `N11_4SdaDefs`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sda
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Rdd2 (Ana)
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_3Fin
open Strand (Based)

variable {A : Scheme}

/-- What the assembly needs of the box at the end where the walk arrives. -/
structure ArrivesW (k : ℝ) (J : Junction) (s : Side) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData)
    (place : Key → Fin 2 → ℂ → Sph) : Prop where
  posB : 0 < B
  posδ : 0 < δ
  posH : 0 < H
  posM : 0 < M
  posq : 0 < q
  valid : (J.box (.walk s)).F.valid N H
  meas : Measurable alt
  comp : ∀ x : ArrChord, OKW J (.walk s) x r N₀ B₀ → x.P.trace ⊆ closure half → ∃ A : Comparison 2, arrivalW (J.box (.walk s)).F A r N B δ H ∧
    A.before.d = x.zoomed J (.walk s) ∧ A.alt.d = alt (x.key J (.walk s)) ∧ A.alt.d.good ∧
    (∀ i, EqOn (A.before.place i) (place (x.key J (.walk s)) i) withRails) ∧
    Near M ((J.box (.walk s)).F.outer.complete A.before.d k) ((J.box (.walk s)).F.outer.complete A.alt.d k) ∧
    (Rom.LongFlanks J (.walk s) x → q ≤ ((J.box (.walk s)).F.outer.complete A.alt.d k).real univ)

theorem boxed_ne {i : Bool} {e : End} {u : Wall} (h : N11_4Sde.Boxed i e u) : e.wallValue u ≠ 0 := by
  cases i
  · exact ne_of_lt (by simpa [N11_4Sde.Boxed] using h)
  · exact ne_of_gt (by simpa [N11_4Sde.Boxed] using h)

theorem arriveW {k : ℝ} (hk : ordinary k) {p : Profile} {L : ℝ} (hL : 64 ≤ L) (hA : N11_4Gek.AdmUsedK p L A) {e : End} {J : Junction}
    (hJ : Based p L A e J) {s : Side} (hs : e.wallValue (p.wall s) ≠ 0) {r : Side → ℝ} (hr : ∀ t, -2 < r t) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (B δ H M q : ℝ) (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), ArrivesW k J s r N₀ B₀ N B δ H M q alt place := by
  have ok := hJ.ok
  have al : J.allows (.walk s) := by
    show J.e.wallValue (J.p.wall s) ≠ 0
    rw [hJ.at_, hJ.prof]; exact hs
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, ma, hx⟩ := arrivalAtW_walk s J ok al (hJ.edge s al) r hr N₀ B₀
  have hv' := N11_3Rmu.valid_of_boxValid hv
  obtain ⟨M, hM, hn⟩ := N11_4Rdr.near_of hk hδ hB hH hr hv' (Crl.launch_far hv (ok.models.edgeInner _ s al))
  have hst : Rom.Site J (.walk s) := by
    refine ⟨ok, ?_, ?_, by simp, al, ⟨s, al⟩, hJ.mid, hJ.edge⟩
    · rw [hJ.lab, hJ.prof, hJ.at_, hJ.len]; exact hA.kept.1.guarded e
    · rw [hJ.lab, hJ.prof, hJ.at_, hJ.len]; exact hA.2 e
  obtain ⟨η, hη, hrm⟩ := roomW (κ := .walk s) (by rw [hJ.len]; exact hL) hst r N₀ B₀
  obtain ⟨q, hq, hm⟩ := N11_2Fin.n11_2 k η B hk hη hB N r hr
  refine ⟨N, B, δ, H, M, q * Real.exp (-M), alt, place, hB, hδ, hH, hM, by positivity, hv', ma, fun x hok hhf => ?_⟩
  obtain ⟨C, c1, c2, c3, -, c5⟩ := hx x hok hhf
  have g := c1.1.2.2.2.1 true
  have g' := c1.1.2.2.2.1 false
  refine ⟨C, c1, c2, c3, g.1, c5, hn C c1, fun hl => ?_⟩
  have := hm C.before.d _ g'.1 g'.2.1 hv.2.2.1 hv.2.2.2.1 (by
    show (J.edge J.h s).outer.room _ _ _
    rw [c2, (ok.models.edgeBox _ s al).outer]
    exact hrm x hok hl)
  have f1 : IsFiniteMeasure ((J.box (.walk s)).F.outer.complete C.before.d k) := ⟨(complete_le hk g'.1 _).trans_lt ENNReal.one_lt_top⟩
  have f2 : IsFiniteMeasure ((J.box (.walk s)).F.outer.complete C.alt.d k) := ⟨(complete_le hk g.1 _).trans_lt ENNReal.one_lt_top⟩
  exact N11_4Rdr.mass_near (hn C c1) this

/-! ### The key -/

/-- The key, read from what is seen of the environment and the arc. -/
def keyV (J : Junction) (s : Side) (D₁ : ℝ) (z : View × Curve) : Key :=
  (fun t => J.nearArc (J.deep D₁) (if t = s then alongRay s else restoreCurve z.1.1.1 z.1.2.1), J.nearSlit (J.deep D₁) z.2)

theorem meas_keyV (J : Junction) (s : Side) (D₁ : ℝ) : Measurable (keyV J s D₁) := by
  refine (measurable_pi_iff.2 fun t => (N11_4Rdr.meas_nearArc J _).comp ?_).prodMk ((N11_4Rdr.meas_nearSlit J _).comp measurable_snd)
  by_cases h : t = s
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]
    exact N11_4Rdr.meas_restoreCurve measurable_fst.fst.fst measurable_fst.snd.fst

section
variable {Φ : Strand A} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {ρ : Side → Sph → ℝ} {x y : Curve} {u : Curve × Curve} {m : Curve} {d : ChordData}

theorem FineW.key (h : FineW Φ r N₀ B₀ ρ x y u m d) : (chd Φ x y u m d).key Φ.J₁ (.walk Φ.s) = keyOf Φ x y m := Prod.ext rfl h.slit

theorem FineW.keyV (h : FineW Φ r N₀ B₀ ρ x y u m d) (hx : restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x) = x) :
    N11_4Sda.keyV Φ.J₁ Φ.s Φ.D₁ (Φ.view x y, m) = keyOf Φ x y m := by
  refine Prod.ext (funext fun t => ?_) rfl
  show Φ.J₁.nearArc _ (if t = Φ.s then _ else restoreCurve (Φ.C.middle Φ.L Φ.D false x) (Φ.C.missing Φ.L Φ.D false x)) = Φ.J₁.nearArc _ (flk Φ x y t)
  by_cases ht : t = Φ.s
  · rw [ht, h.ray]; simp
  · rw [hx]; simp [flk, ht]

theorem long_of {Dm : ℝ} (hΦ : Φ.OK Dm) (hJ : Φ.J₁.e = Φ.b) (hx : x ∈ Φ.mids true) : Rom.LongFlanks Φ.J₁ (.walk Φ.s) (chd Φ x y u m d) := by
  intro s t hs ht
  obtain rfl : Φ.s = s := by simpa using hs
  have h1 := hx.2 Φ.b
  have T := hΦ.tied₁
  rw [T.label, T.height, ← hJ] at h1
  show (Φ.J₁.A.mid Φ.J₁.i).uses _ true (zoomEnd _ _ (flk Φ x y t))
  simp only [flk, ht, ite_false]
  exact h1

end

/-! ### One strand -/

/-- The data of the arrival for one strand, with the closeness along the depths `ρ j`. -/
structure FoundW (Q : ArrData) (Φ : Strand A) (M : ℝ) (ρ : ℕ → ℝ) : Prop where
  holds : ArrHolds Q Φ M
  near : ∀ j : ℕ, Φ.p.clearEnds (Φ.D - 2*ρ j) → ArrNear Q Φ (ρ j) (3 * (1/((j:ℝ)+1)))

/-- **The measure part.** -/
theorem box_strand {Φ : Strand A} {κ : Kernel ((View × (Curve × Curve)) × Curve) Curve} [IsFiniteKernel κ] {G : Set ((View × (Curve × Curve)) × Curve)}
    (hG : Ana G) {f : Curve → Curve} (hf : Measurable f) (hsub : Φ.mids true ⊆ Φ.mids false)
    (good : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ G) ∧
      Φ.law₂ x y = Φ.law₁ x y ⊗ₘ ((κ.map f).comap (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop)))
    {e : Kernel ChordData Curve} [IsFiniteKernel e] (he : ∀ d, e d univ ≤ 1) {alt : Key → ChordData} (ha : Measurable alt)
    {key : View × Curve → Key} (mk : Measurable key) {M₀ q M : ℝ} (hM₀ : 0 < M₀) (hM : M₀ ≤ M) (hq : 1/M ≤ q)
    (law : ∀ z ∈ G, Near M₀ (κ z) (e (alt (key (z.1.1, z.2)))))
    (low : ∀ x ∈ Φ.mids true, ∀ y u m, ((Φ.view x y, u), m) ∈ G → q ≤ (e (alt (key (Φ.view x y, m)))).real univ)
    {ρ : ℕ → ℝ} (rel' : ∀ j : ℕ, Φ.p.clearEnds (Φ.D - 2*ρ j) → ∀ z ∈ G, ∀ z' ∈ G, (z, z') ∈ rel Φ.i Φ.s Φ.C Φ.p Φ.L Φ.D (ρ j) →
      key (z.1.1, z.2) = key (z'.1.1, z'.2) ∧ Near (1/((j:ℝ)+1)) (κ z) (κ z')) : ∃ Q : ArrData, FoundW Q Φ M ρ := by
  let e' : Kernel Key Curve := (e.comap alt ha).map f
  let κ' := κ.map f
  have e'z : ∀ a, e' a = (e (alt a)).map f := fun a => Kernel.map_apply _ hf _
  have κ'z : ∀ a, κ' a = (κ a).map f := fun a => Kernel.map_apply _ hf _
  let r : ℕ → Set (((View × (Curve × Curve)) × Curve) × ((View × (Curve × Curve)) × Curve)) := fun j =>
    {x | Φ.p.clearEnds (Φ.D - 2*ρ j) ∧ x ∈ rel Φ.i Φ.s Φ.C Φ.p Φ.L Φ.D (ρ j)}
  have ar : ∀ j, Ana (r j) := fun j => by
    by_cases hc : Φ.p.clearEnds (Φ.D - 2*ρ j)
    · simpa [r, hc] using ana_rel Φ.i Φ.s Φ.C Φ.p Φ.L Φ.D (ρ j)
    · simpa [r, hc] using (MeasurableSet.empty (α := ((View × (Curve × Curve)) × Curve) × ((View × (Curve × Curve)) × Curve))).ana
  have mkey : Measurable fun z : (View × (Curve × Curve)) × Curve => key (z.1.1, z.2) := mk.comp (by fun_prop)
  obtain ⟨g, T, mg, bg, mT, hGT, hlaw, hnear⟩ := N11_4Rdr.pack mkey e' κ' hM₀ hG (fun z hz => by
      rw [e'z, κ'z]; exact (law z hz).map hf) ar (ε := fun j => 1/((j:ℝ)+1)) (fun j => by positivity)
    (fun j z hz z' hz' h => (rel' j h.1 z hz z' hz' h.2).1) fun j z hz z' hz' h => by
      rw [κ'z, κ'z]; exact (rel' j h.1 z hz z' hz' h.2).2.map hf
  have mE : Measurable fun z : View × (Curve × Curve) => key (z.1, z.2.2) := mk.comp (by fun_prop)
  let Q : ArrData := ⟨e'.comap _ mE, g, T, inferInstance, mg, mT⟩
  have hker : ∀ v (z : (Curve × Curve) × Curve), Q.ker v z = weight (e' (key (v, z.2))) fun t => Real.exp (g (((v, z.1), z.2), t)) := fun v z => by
    show (Kernel.withDensity _ _) z = _
    rw [Kernel.withDensity_apply _ (by
      show Measurable fun q : ((Curve × Curve) × Curve) × Curve => ENNReal.ofReal (Real.exp (g (((v, q.1.1), q.1.2), q.2)))
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (mg.comp (by fun_prop))))]
    rfl
  have mass : ∀ a, (e' a).real univ = (e (alt a)).real univ := fun a => by
    rw [e'z, measureReal_def, measureReal_def, Measure.map_apply hf MeasurableSet.univ, preimage_univ]
  refine ⟨Q, ⟨fun z => (bg z).trans hM, fun z => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun j hc => ?_⟩
  · show e' _ univ ≤ 1
    rw [e'z, Measure.map_apply hf MeasurableSet.univ, preimage_univ]
    exact he _
  · filter_upwards [good x hx] with y ⟨h1, h2⟩
    have : IsSFiniteKernel (Q.ker (Φ.view x y)) := by
      unfold N11_4Sde.ArrData.ker
      exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ fun _ _ => ENNReal.ofReal_ne_top
    rw [h2]
    refine Measure.compProd_congr ?_
    filter_upwards [h1] with z hz
    rw [hker]
    exact hlaw _ hz
  · filter_upwards [good x hx] with y ⟨h1, _⟩
    exact h1.mono fun z hz => hGT hz
  · filter_upwards [good x (hsub hx)] with y ⟨h1, _⟩
    filter_upwards [h1] with z hz
    show 1/M ≤ (e' (key (Φ.view x y, z.2))).real univ
    rw [mass]
    exact hq.trans (low x hx y z.1 z.2 hz)
  · intro v v' u m m' hx hy hv hm
    obtain ⟨b1, b2⟩ := hnear j _ hx _ hy ⟨hc, ⟨hv, rfl⟩, hm⟩
    exact ⟨congrArg e' b1, b2⟩

end IGBlueprint.Lib.N11_4Sda
