import IGBlueprint.Lib.N11_4SdgSt
import IGBlueprint.Lib.N11_4SdgKer
import IGBlueprint.Lib.N11_4SdgThn
import IGBlueprint.Lib.N11_4SdgLaw

/-! # Node 11.4, the walk side: `GoodStepW` from its six parts

The good points are those seen in `SeeStep` whose path ends under way at the gate (`comes`); there the law of the rest is the kernel of `arrival_ker`.
`placed_of`: a good point is a point of `PlacedW`. `goodStepW`: **`GoodStepW` from `EnvStep`, `SeeStep`, `OffStep`, `DetStep`, `CodeStep`, `LawStep`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY view_good res_view mem_goodV pre_good meas_resX meas_resY mCut_closed)
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

theorem ana_goodV (H : Geo Φ) {G : Set (Curve × Curve)} (aG : Ana G) : Ana (goodV Φ G) := by
  have h1 := (N11_4Sdp.meas_goodV H (MeasurableSet.univ (α := Curve × Curve))).ana
  have h2 : goodV Φ G = goodV Φ univ ∩ (fun v => (resX v, resY Φ.i v)) ⁻¹' G := by
    ext v; exact ⟨fun h => ⟨⟨h.1, h.2.1, trivial, h.2.2.2⟩, h.2.2.1⟩, fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩⟩
  rw [h2]
  exact h1.inter (aG.preimage (meas_resX.prodMk (meas_resY Φ.i)))

theorem res_dummy (v : View) (hi : Φ.i = true) : resY Φ.i v = default := by unfold resY; rw [hi]; rfl

theorem tip_off (e : End) : e.turn (pt 0) ∉ half := by
  cases e
  · exact StrongMarkov.pt_zero_not_mem_half
  · show exchange (pt 0) ∉ half
    rw [N17_2Ends.exchange_pt_zero]; exact N17_2Comp.pole_not_mem_half

/-- What the box of the far end gives. -/
theorem box_ok (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (hb : Boxed Φ.i Φ.b Φ.u) :
    Φ.F₁.F.outer.valid ∧ Φ.F₁.F.box.valid ∧ Φ.F₁.F.box.v ⊆ half := by
  have hw : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by rw [B₁.at_, B₁.prof]; exact (N11_4Sdj.act_box hb).2
  have V := (B₁.ok.models.edgeBox Φ.J₁.h Φ.s hw).valid
  exact ⟨V.2.2.1, V.1, (image_mono fun _ h => h.1).trans V.1.2.2⟩

/-- **A good point is a point of the arrival.** -/
theorem placed_of (hk : ordinary Φ.k) (he : Φ.J₁.e = Φ.b) {x y : Curve} {u : Curve × Curve} {m : Curve} {w : Wall} {φ : SphereMap} (hx : x ∈ Φ.mids false)
    (hy : Before Φ y) (B : BedOf Φ x y w φ) (S : Seen Φ x y u m) {c : Cursor} {z b : Curve} {d : ChordData}
    (U : Under (sd Φ) w φ Φ (way u m) c z b d) : PlacedW Φ x y u m d := by
  obtain ⟨h, hS⟩ := runs_st hk B.valid U.runs
  refine ⟨hx, fun hi => ⟨hy hi, S.first hi⟩, S.walk, ⟨fun hi => ?_, fun hi => ?_⟩, fun R hR hp => thin_of_bare (under_good U) he S.bare R hR hp⟩
  · obtain ⟨rfl, rfl⟩ := B.up hi
    rw [show sd Φ = Φ.s from ite_eq_left hi] at hS
    exact ⟨h, c, z, b, hS, U.stroke⟩
  · obtain ⟨a, v, hB, rfl, rfl⟩ := B.down hi
    rw [show sd Φ = Φ.s.opp by unfold sd; rw [hi]; rfl] at hS
    exact ⟨a, v, h, c, z, b, hB, hS, U.stroke⟩

/-- The view and the path up to the gate. -/
def rd (q : (View × (Curve × Curve)) × Curve) : View × Curve := (q.1.1, way q.1.2 q.2)

theorem meas_rd : Measurable rd := by
  have a : Measurable fun q : (View × (Curve × Curve)) × Curve => q.1.1 := measurable_fst.comp measurable_fst
  have b : Measurable fun q : (View × (Curve × Curve)) × Curve => (q.1.2, q.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have c : Measurable ((fun z : (Curve × Curve) × Curve => way z.1 z.2) ∘ fun q : (View × (Curve × Curve)) × Curve => (q.1.2, q.2)) := meas_way.comp b
  exact a.prodMk c

/-- The good points. -/
def goods (Φ : Strand A) (T : Set ((View × (Curve × Curve)) × Curve)) (V : Set View) (w : View → Wall) (φ : View → SphereMap) :
    Set ((View × (Curve × Curve)) × Curve) := T ∩ rd ⁻¹' comes Φ (sd Φ) V w φ

section
variable {T : Set ((View × (Curve × Curve)) × Curve)} {V : Set View} {w : View → Wall} {φ : View → SphereMap} {x y : Curve} {v : View}

/-- Almost every walk with the event `Mid` is a good point. -/
theorem good_ae (G : Geo Φ) (hg : Φ.V Φ.b = gt Φ) (aT : Ana T) (aC : Ana (comes Φ (sd Φ) V w φ)) (hv : v ∈ V) (aS : Ana {c | Φ.Mid y c})
    (g3 : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → ((v, Φ.front c), Φ.arc c) ∈ T)
    (off : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Disjoint (Φ.path c).trace (Φ.V Φ.b))
    (L1 : ∀ᵐ c ∂Φ.run x y, c ∈ Hit Φ → ∃ c' z b d, Under (sd Φ) (w v) (φ v) Φ (c.through (gt Φ)) c' z b d) :
    ∀ᵐ z ∂Φ.law₁ x y, ((v, z.1), z.2) ∈ goods Φ T V w φ := by
  have aQ : Ana {z : (Curve × Curve) × Curve | ((v, z.1), z.2) ∈ goods Φ T V w φ} :=
    (aT.inter (aC.preimage meas_rd)).preimage (f := fun z : (Curve × Curve) × Curve => ((v, z.1), z.2)) (by fun_prop)
  refine ae_map_ana (meas_prs G) aQ ((ae_restrict_iff'₀ (ana_null aS _)).2 ?_)
  filter_upwards [g3, off, L1] with c k1 k2 k3 hc
  obtain ⟨a1, a2, -, -⟩ := cut_mid G hg hc (k2 hc)
  obtain ⟨c', z, b, d, U⟩ := k3 a1
  rw [a2] at U
  exact ⟨k1 hc, hv, c', z, b, d, U⟩

/-- The law of the rest is the kernel of the good points. -/
theorem good_law (G : Geo Φ) (hg : Φ.V Φ.b = gt Φ) (hh : ht Φ = Φ.h Φ.b) (he : Φ.J₁.e = Φ.b) (hb : Boxed Φ.i Φ.b Φ.u) (aS : Ana {c | Φ.Mid y c})
    (off : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Disjoint (Φ.path c).trace (Φ.V Φ.b)) (κ₀ : Kernel (View × Curve) Curve) [IsFiniteKernel κ₀]
    (L2 : ((Φ.run x y).restrict (Hit Φ ∩ Fol Φ)).map (fun c => (c.through (gt Φ), c.after (c.through (gt Φ)))) =
      (((Φ.run x y).restrict (Hit Φ)).map fun c => c.through (gt Φ)) ⊗ₘ
        ((κ₀.comap (Prod.mk v) measurable_prodMk_left).map (zoomEnd Φ.J₁.e (-(ht Φ))))) :
    Φ.law₂ x y = Φ.law₁ x y ⊗ₘ (((κ₀.comap rd meas_rd).map (zoomEnd Φ.J₁.e (-(ht Φ)))).comap
      (fun z : (Curve × Curve) × Curve => ((v, z.1), z.2)) (by fun_prop)) := by
  have hz := N11_4ProtectedStroke.meas_zoom Φ.J₁.e (-(ht Φ))
  refine law_part G hg hh he hb aS off (fun z => ?_) L2
  rw [Kernel.comap_apply, Kernel.map_apply _ hz, Kernel.map_apply _ hz, Kernel.comap_apply, Kernel.comap_apply]
  rfl

end

/-- The environment of a strand: what `EnvStep`, `SeeStep` and `arrival_ker` give. -/
structure Bed (Φ : Strand A) (T : Set ((View × (Curve × Curve)) × Curve)) (G₀ : Set (Curve × Curve)) (w : View → Wall) (φ : View → SphereMap)
    (κ₀ : Kernel (View × Curve) Curve) : Prop where
  law : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G₀ ∧ Φ.run x y = (N11_4Strokes.upLaw Φ.k (sd Φ) (w (Φ.view x y))).map fun c => c.map (φ (Φ.view x y))
  bed : ∀ x y, (x, y) ∈ G₀ → x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → BedOf Φ x y (w (Φ.view x y)) (φ (Φ.view x y))
  anaT : Ana T
  see : ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Ana {c | Φ.Mid y c} ∧ ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → ((Φ.view x y, Φ.front c), Φ.arc c) ∈ T
  seen : ∀ x y u m, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → ((Φ.view x y, u), m) ∈ T → Seen Φ x y u m
  anaC : Ana (comes Φ (sd Φ) (goodV Φ G₀) w φ)
  fin : IsFiniteKernel κ₀
  ker : ∀ v ∈ goodV Φ G₀, ∀ P c z b d, Under (sd Φ) (w v) (φ v) Φ P c z b d → κ₀ (v, P) = N11_4Sda.awl Φ d

theorem exists_bed (E : EnvStep) (S : SeeStep) (D : DetStep) (C : CodeStep) (hk : ordinary Φ.k) (hp : Φ.p.valid)
    (h1 : Φ.p.one = none) (G : Geo Φ) (hD : 40 * Φ.L < Φ.D) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : Boxed Φ.i Φ.b Φ.u) : ∃ T G₀ w φ κ₀, Bed Φ T G₀ w φ κ₀ := by
  obtain ⟨G₀, w, φ, f, aG₀, mw, mf, hE, hBed⟩ := E Φ hk hp h1 G hD
  obtain ⟨T, aT, hT, hSeen⟩ := S Φ Dm hk hp h1 G hD B₁ ok hb
  have bed : ∀ v ∈ goodV Φ G₀, BedOf Φ (resX v) (resY Φ.i v) (w v) (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half) := fun v hv => by
    have h := hBed _ _ hv.2.2.1 hv.1 hv.2.1 (res_dummy v)
    rwa [view_good hv] at h
  obtain ⟨aC, κ₀, fκ, hκ⟩ := arrival_ker (Φ := Φ) D C hk (box_ok B₁ hb).1 (sd Φ) (ana_goodV G aG₀) mw mf fun v hv =>
    ⟨(bed v hv).1.valid, (bed v hv).1.cht, (bed v hv).2⟩
  exact ⟨T, G₀, w, φ, κ₀, hE, fun x y a b c d => (hBed x y a b c d).1, aT, hT, hSeen, aC, fκ, hκ⟩

section
variable {T : Set ((View × (Curve × Curve)) × Curve)} {G₀ : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {κ₀ : Kernel (View × Curve) Curve}

theorem Bed.laws (X : Bed Φ T G₀ w φ κ₀) (O : OffStep) (L : LawStep) (hk : ordinary Φ.k) (hp : Φ.p.valid)
    (G : Geo Φ) (hD : 40 * Φ.L < Φ.D) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : Boxed Φ.i Φ.b Φ.u) (x : Curve) (hx : x ∈ Φ.mids false) :
    ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ goods Φ T (goodV Φ G₀) w φ) ∧
      Φ.law₂ x y = Φ.law₁ x y ⊗ₘ (((κ₀.comap rd meas_rd).map (zoomEnd Φ.J₁.e (-(ht Φ)))).comap
        (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop)) := by
  have := X.fin
  obtain ⟨bT, bB, bv⟩ := box_ok B₁ hb
  obtain ⟨hh, hg⟩ := gt_eq B₁ ok hb
  filter_upwards [X.law x hx, X.see x hx, pre_good G x] with y ⟨g1, g2⟩ ⟨aS, g3⟩ ⟨hy, hd⟩
  have hv : Φ.view x y ∈ goodV Φ G₀ := mem_goodV G hD hx hy hd g1
  have B := X.bed x y g1 hx hy hd
  obtain ⟨L1, L2⟩ := L Φ hk (sd Φ) (w (Φ.view x y)) (φ (Φ.view x y)) B.valid B.cht (by rw [B.zero]; exact tip_off _) bT bB bv
    (O Φ Dm hp G B₁ ok hb x y _ _ hx hy B)
  rw [← g2] at L1 L2
  have off : ∀ᵐ c ∂Φ.run x y, Φ.Mid y c → Disjoint (Φ.path c).trace (Φ.V Φ.b) :=
    g3.mono fun c h hc => path_off G B₀ hy hb (X.seen x y _ _ hx hy hd (h hc)) rfl
  exact ⟨good_ae G hg X.anaT X.anaC hv aS g3 off L1, good_law G hg hh B₁.at_ hb aS off κ₀
    (L2 (κ₀.comap (Prod.mk (Φ.view x y)) measurable_prodMk_left) inferInstance fun P c z b d U => X.ker _ hv P c z b d U)⟩

theorem Bed.place (X : Bed Φ T G₀ w φ κ₀) (hk : ordinary Φ.k) (he : Φ.J₁.e = Φ.b) (q : (View × (Curve × Curve)) × Curve)
    (hq : q ∈ goods Φ T (goodV Φ G₀) w φ) : ∃ x y d, PlacedW Φ x y q.1.2 q.2 d ∧ q.1.1 = Φ.view x y ∧ κ₀.comap rd meas_rd q = N11_4Sda.awl Φ d := by
  obtain ⟨⟨v, u⟩, m⟩ := q
  obtain ⟨q1, hv, c, z, b, d, U⟩ := hq
  change v ∈ goodV Φ G₀ at hv
  change Under (sd Φ) (w v) (φ v) Φ (way u m) c z b d at U
  have ev : Φ.view (resX v) (resY Φ.i v) = v := view_good hv
  have B := X.bed _ _ hv.2.2.1 hv.1 hv.2.1 (res_dummy v)
  have S := X.seen (resX v) (resY Φ.i v) u m hv.1 hv.2.1 (res_dummy v)
  rw [ev] at B S
  exact ⟨resX v, resY Φ.i v, d, placed_of hk he hv.1 hv.2.1 B (S q1) U, ev.symm, X.ker v hv _ _ _ _ _ U⟩

end

/-- **`GoodStepW` from its six parts**, for both walks. -/
theorem goodStepW {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (E : EnvStep) (S : SeeStep) (O : OffStep)
    (D : DetStep) (C : CodeStep) (L : LawStep) : GoodStepW i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL A hA J₀ J₁ hB₀ hB₁ s hb
  refine ⟨80 * L₀, fun Cp D' D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ le_rfl ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L₀ ≤ D' := ok.deep
    show 40 * L₀ < D'
    linarith
  obtain ⟨T, G₀, w, φ, κ₀, X⟩ := exists_bed (Φ := Φ) E S D C hk hp h1 G hD hB₁ ok hb
  have := X.fin
  exact ⟨κ₀.comap rd meas_rd, goods Φ T (goodV Φ G₀) w φ, inferInstance, X.anaT.inter (X.anaC.preimage meas_rd),
    X.laws O L hk hp G hD hB₀ hB₁ ok hb, X.place hk hB₁.at_⟩

end IGBlueprint.Lib.N11_4Sdg
