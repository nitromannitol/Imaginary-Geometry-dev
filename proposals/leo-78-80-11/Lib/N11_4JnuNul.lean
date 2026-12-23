import IGBlueprint.Lib.N11_4ArvEnd
import IGBlueprint.Lib.N11_4JnuStk
import IGBlueprint.Lib.S2_WallChange

/-!
# Node 11.4, the join with the repaired rear clause `beyondU`: the redrawn chord from its data

`Half.bounds`, `protected_null` and `redraw_of_data` of `S2_WallChange`.
Copies with these replacements: `openRoute` becomes `openRouteU`, `Supported` becomes `SupportedU`, `DepartureStmt` becomes
`DepartureStmtU`, `N11_3WR` becomes `N11_3WU`, `front_boundsW` becomes `front_boundsWRt beyondU`. The names are the old ones, the name space is new.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Jnu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4Gate IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_3Rmu (DepartureStmtU openRouteU_mono SingleWU N11_3WU)
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.Root11_4Redraw
open IGBlueprint.Lib.N14_1FinTrcRom (beyondU)


/-- The single transition, as absolute continuity: from above everywhere, from below where there is
room. -/
theorem Half.bounds {F : BoxData} {k : ℝ} (h1 : N11_1W) (h3 : N11_3WU) (hk : ordinary k) (X : Half F k) :
    X.T.law F k ≪ X.T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → X.T.SupportedU F X.G k X.r X.r' X.δ Z →
        (X.T.reference F k).restrict Z ≪ X.T.law F k := by
  obtain ⟨M, _, h⟩ := N11_3Rmu.single_transitionWU h1 h3 k X.δ X.B X.H hk X.δ_pos X.B_pos X.H_pos X.N X.n
    X.r X.r' X.r_gt X.r'_gt F X.G X.F_valid X.G_valid X.F_far X.G_far
  obtain ⟨_, up, low⟩ := h X.T X.valid
  exact ⟨Measure.absolutelyContinuous_of_le_smul up,
    fun Z hZ hr => Measure.absolutelyContinuous_of_le_smul (low Z hZ hr)⟩

/-- The protected side: a set of records of the redrawn stroke which the protected chord does not charge
on the test is not charged by the protected chord after almost any departure. -/
theorem protected_null {k : ℝ} (hk : ordinary k) {p : Profile} (hgood : (base k p).good)
    (hlegal : (p.protectedWord k).legal) (hdep : DepartureStmtU) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : N11_3WU) {L : ℝ} {A : Scheme} {w : Walks} {E E' : Set Curve} {Rc : Curve → Curve}
    (X : XData k p L A w E Rc) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ r₀ r₁ ρ N₀ B₀) (mE : MeasurableSet E)
    (up : ReadUp k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (p.reference k) E Rc)
    (down : ReadDown k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (X.J₀.A.mid X.J₀.i).longer
      (X.J₁.A.mid X.J₁.i).longer (p.reference k) E E' Rc)
    (sub : E' ⊆ E) (Z : Set Curve) (mZ : MeasurableSet Z) (hZ : Z ⊆ X.Rec)
    (hnull : p.reference k (E ∩ Rc ⁻¹' Z) = 0) :
    ∀ᵐ u ∂fr k X.J₀ (base k p) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 := by
  have Jok₀ := X.ok₀
  have Jok₁ := X.ok₁
  -- the three statements at these junctions
  obtain ⟨N1, B1, δ1, H1, hB1, hδ1, hH1, hF1, hdep1⟩ := hdep X.J₀ Jok₀ .free trivial X.used_mid₀ r₀ hr₀ N₀ B₀
  obtain ⟨N2, B2, δ2, H2, hB2, hδ2, hH2, hF2, alt₂, place₂, _, harr2⟩ :=
    IGBlueprint.Lib.N11_4Arv.arrivalAt_free X.J₁ Jok₁ trivial X.used_mid₁ r₁ hr₁ N₀ B₀
  obtain ⟨N3, B3, δ3, hB3, hδ3, Cm, alt₃, place₃, _, hker, hval, _⟩ :=
    hmid X.J₀ X.J₁ X.ends .free trivial trivial r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀
  set N : ℕ := N1 + N2 + N3 + (X.J₀.A.mid X.J₀.i).longer.n + (X.J₁.A.mid X.J₁.i).longer.n with hN
  set B : ℝ := B1 + B2 + B3 with hB
  set H : ℝ := H1 + H2 with hH
  set δ : ℝ := min δ1 (min δ2 δ3) with hδd
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  have Bpos : 0 < B := by linarith
  have Hpos : 0 < H := by linarith
  have n1 : N1 ≤ N := by omega
  have n2 : N2 ≤ N := by omega
  have n3 : N3 ≤ N := by omega
  have b1 : B1 ≤ B := by linarith
  have b2 : B2 ≤ B := by linarith
  have b3 : B3 ≤ B := by linarith
  have d1 : δ ≤ δ1 := min_le_left _ _
  have d2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
  have e1 : H1 ≤ H := by linarith
  have e2 : H2 ≤ H := by linarith
  have bF : BoxOK (box₀ X.J₀) N H := ⟨boxValid_monoR n1 e1 hF1, X.far₀⟩
  have bG : BoxOK (box₁ X.J₁) N H := ⟨boxValid_monoR n2 e2 hF2, X.far₁⟩
  have nar₀ : Narrower (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer N :=
    ⟨X.narrow₀.valid, by omega, X.narrow₀.follows⟩
  have nar₁ : Narrower (box₁ X.J₁) (X.J₁.A.mid X.J₁.i).longer N :=
    ⟨X.narrow₁.valid, by omega, X.narrow₁.follows⟩
  obtain ⟨Ac, hAc, hAd, -, hopen⟩ := hdep1 ⟨X.D₀, base k p, c⟩ Sx.depart
  obtain ⟨Rm, rdm, physm, Kpm, m1, m2, m3, m4, mx⟩ := hker k hk
  have M : MidFacts k X.J₀ X.J₁ r₀ r₁ ρ N₀ B₀ N B δ Cm Rm rdm physm Kpm :=
    { fin := m1
      meas_rd := m2
      meas_phys := m3
      meas_Kp := m4
      valid := fun y hy => validW_mono n3 b3 d3 (hval y hy).1
      ref := fun y hy => (mx y hy).1
      law := fun y hy => (mx y hy).2.1
      arc := fun y hy => (mx y hy).2.2.1
      pre := fun y hy => (mx y hy).2.2.2.1
      ae := fun y hy => (mx y hy).2.2.2.2.1
      stop := fun y hy => (mx y hy).2.2.2.2.2 }
  have := M.fin
  obtain ⟨T, g, Rec, hsub, hT, hTn, mg, mRec, mW, gdef, Td, TR, supp, lawdown, _⟩ :=
    strokes_of_rec hk hgood hlegal X.bottom Sx bF bG nar₀ nar₁ Ac
      (departureW_mono n1 b1 hδ d1 e1 hAc) hAd
      (fun cr hcr => openRouteU_mono d1 (hopen (by simp) X.used₀ cr hcr))
      alt₂ (fun y hy => by
        obtain ⟨A₂, a1, a2, a3, a4, -⟩ := harr2 y hy
        exact ⟨A₂, arrivalW_mono n2 b2 d2 e2 a1, a2, a3, room_mono d2 (a4 (by simp) X.used₁)⟩)
      Cm Rm rdm physm Kpm M (base_law k p) mE up down X.Rec X.mRec X.hRec
  -- the narrowed stroke does not charge the records
  have law0 : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).law (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k
      ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) = 0 :=
    le_antisymm ((lawdown Z mZ).trans (le_of_eq
      (measure_mono_null (inter_subset_inter_left _ sub) hnull))) bot_le
  let Y : Half (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k :=
    { G := narrowBox (box₁ X.J₁) (X.J₁.A.mid X.J₁.i).longer, N := N, n := 3, B := B, δ := δ, H := H,
      r := r₀, r' := r₁, T := narrowStroke T (X.J₁.A.mid X.J₁.i).longer, B_pos := Bpos, δ_pos := hδ,
      H_pos := Hpos, r_gt := hr₀, r'_gt := hr₁, F_valid := valid_narrow bF.1 nar₀,
      G_valid := valid_narrow bG.1 nar₁, F_far := bF.2, G_far := bG.2, valid := hTn }
  have low := (Half.bounds h1 h3 hk Y).2 _ mW supp
  have ref0 : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).reference
      (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k
      ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) = 0 := by
    have h := low law0
    rw [Measure.restrict_apply (mW.inter (mZ.preimage mg))] at h
    rwa [inter_eq_left.2 inter_subset_left] at h
  -- the reference of the middle, at almost every crossing
  have mS : MeasurableSet ({q : Curve × Curve | q.1 ∈ (box₀ X.J₀).K ∧ g q ∈ Rec} ∩ g ⁻¹' Z) :=
    mW.inter (mZ.preimage mg)
  have mK : MeasurableSet (box₀ X.J₀).K := bF.1.2.2.2.2.2.2.1.1
  set f : Curve → ℝ≥0∞ := (box₀ X.J₀).K.indicator (fun cr => T.R cr {v | g (cr, v) ∈ Z}) with hf
  have := T.finR
  have mf : Measurable f :=
    (Kernel.measurable_kernel_prodMk_left (mZ.preimage mg)).indicator mK
  have : IsFiniteMeasure ((box₀ X.J₀).base k) := by
    obtain ⟨_, _, _, _, _, hd⟩ := h3 k δ B H hk hδ Bpos Hpos N r₀ hr₀ (box₀ X.J₀) bF.1
      (launch_notMem_w bF.1.1 bF.2)
    exact hd.1
  have f0 : ∫⁻ cr, f cr ∂(box₀ X.J₀).base k = 0 := by
    have e : (narrowStroke T (X.J₁.A.mid X.J₁.i).longer).reference
        (narrowBox (box₀ X.J₀) (X.J₀.A.mid X.J₀.i).longer) k = (box₀ X.J₀).base k ⊗ₘ T.R := rfl
    rw [e, Measure.compProd_apply mS] at ref0
    rw [← ref0]
    refine lintegral_congr fun cr => ?_
    by_cases hcr : cr ∈ (box₀ X.J₀).K
    · rw [hf, indicator_of_mem hcr]
      congr 1
      ext v
      exact ⟨fun h => ⟨⟨hcr, hZ.trans hsub h⟩, h⟩, fun h => h.2⟩
    · rw [hf, indicator_of_notMem hcr]
      symm
      refine measure_mono_null (t := ∅) (fun v hv => ?_) measure_empty
      exact hcr hv.1.1
  -- transfer to the departures of the protected chord
  obtain ⟨_, _, _, _, _, hd⟩ := h3 k δ B H hk hδ Bpos Hpos N r₀ hr₀ (box₀ X.J₀) bF.1
    (launch_notMem_w bF.1.1 bF.2)
  obtain ⟨_, hup, _⟩ := N11_3Rmu.front_boundsWRt beyondU T (box₀ X.J₀) k bF.1.1 hd hT.dep hT.dom
  have efront : T.front (box₀ X.J₀) k = fr k X.J₀ (base k p) X.D₀ := by
    show ((T.d.law k).restrict (box₀ X.J₀).startEvent).map (box₀ X.J₀).box.toW = _
    rw [Td]; rfl
  have mcr : Measurable (box₀ X.J₀).box.crossing := N11_3Fin.meas_crossing bF.1.1
  have f1 : ∫⁻ u, f ((box₀ X.J₀).box.crossing u) ∂fr k X.J₀ (base k p) X.D₀ = 0 := by
    have h := hup f mf
    rw [efront, f0, mul_zero] at h
    exact le_antisymm h bot_le
  rw [lintegral_eq_zero_iff (mf.fun_comp mcr)] at f1
  filter_upwards [f1, Sx.middle] with u hu hm hK
  have ok := hm.1
  have xrec : (xm k X.J₀ (base k p) c X.D₀ X.D₁ u).record X.J₀ .free =
      ((X.D₀, X.D₁), c, (box₀ X.J₀).box.crossing u) := by
    show ((X.D₀, X.D₁), c, (box₀ X.J₀).box.crossing
      (zoomEnd X.J₀.e (h₀ X.J₀ X.D₀) (zoomEnd X.J₀.e (-(h₀ X.J₀ X.D₀)) u))) = _
    rw [zoom_neg_cancel]
  set x := xm k X.J₀ (base k p) c X.D₀ X.D₁ u with hx
  set cr := (box₀ X.J₀).box.crossing u with hcrd
  have hR : T.R cr {v | g (cr, v) ∈ Z} = 0 := by
    have : f cr = 0 := hu
    rwa [hf, indicator_of_mem hK] at this
  have mV : MeasurableSet {v | g (cr, v) ∈ Z} := mZ.preimage (mg.comp measurable_prodMk_left)
  have htrue : (Cm x).law k true {v | g (cr, v) ∈ Z} = 0 := by
    rw [M.ref _ ok, xrec, ← TR cr]; exact hR
  have hfalse : (Cm x).law k false {v | g (cr, v) ∈ Z} = 0 :=
    (cmp_ac h1 hk hδ Bpos 3 N (Cm x) (M.valid _ ok)).1 htrue
  have mrd : Measurable fun m => rdm (x.record X.J₀ .free, m) := M.meas_rd.comp measurable_prodMk_left
  rw [M.law _ ok, Measure.map_apply mrd mV, Measure.restrict_apply (mV.preimage mrd)] at hfalse
  refine measure_mono_null (fun μ hμ => ?_) hfalse
  obtain ⟨m, hArc, hpre, hmZ⟩ := hμ
  obtain ⟨s1, s2⟩ := M.stop _ ok m μ hArc hpre
  obtain ⟨_, a2⟩ := M.arc _ ok m hArc
  refine ⟨?_, s1⟩
  show g (cr, rdm (x.record X.J₀ .free, μ)) ∈ Z
  rw [s2, gdef]
  show (zoomEnd X.J₀.e (-(h₀ X.J₀ X.D₀)) cr).join
    (physm (((X.D₀, X.D₁), c, cr), rdm (x.record X.J₀ .free, m))) ∈ Z
  rw [← xrec, a2]
  exact hmZ

/-- The conclusion for one copy and one choice of walks, from the data of the redrawn stroke, the
reading of the protected chord and the comparison of the two chords. -/
theorem redraw_of_data {k : ℝ} (hk : ordinary k) {p : Profile} (hgood : (base k p).good)
    (hlegal : (p.protectedWord k).legal) (hdep : DepartureStmtU) (hmid : MiddleStmt)
    (h1 : N11_1W) (h3 : N11_3WU) {L : ℝ} {A : Scheme} {w : Walks} {E E' : Set Curve} {Rc : Curve → Curve}
    (X : XData k p L A w E Rc) {c : Side → Curve} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hr₀ : ∀ s, -2 < r₀ s) (hr₁ : ∀ s, -2 < r₁ s) (hρ : ∀ s, Measurable (ρ s))
    (Sx : ChordAt k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ r₀ r₁ ρ N₀ B₀) (mE : MeasurableSet E)
    (up : ReadUp k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (p.reference k) E Rc)
    (down : ReadDown k X.J₀ X.J₁ (base k p) c X.D₀ X.D₁ (X.J₀.A.mid X.J₀.i).longer
      (X.J₁.A.mid X.J₁.i).longer (p.reference k) E E' Rc)
    (sub : E' ⊆ E)
    (cmp : ∀ G : Set Curve, (∀ᵐ u ∂fr k X.J₀ (base k p) X.D₀, u ∈ G) →
      ∀ Z : Set Curve, MeasurableSet Z → Z ⊆ Rc '' E →
      ∀ᵐ u' ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u' ∈ (box₀ X.J₀).K →
        ∃ u ∈ G, (box₀ X.J₀).box.crossing u = (box₀ X.J₀).box.crossing u' ∧
          ((sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 →
            (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u').law k
              (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u') = 0))
    (S : Set Curve) (mS : MeasurableSet S) (h0 : p.reference k (E ∩ Rc ⁻¹' S) = 0) :
    p.redraw k (shields w) (E ∩ Rc ⁻¹' S) = 0 := by
  set Z : Set Curve := S ∩ X.Rec with hZdef
  have mZ : MeasurableSet Z := mS.inter X.mRec
  have hZ : Z ⊆ X.Rec := inter_subset_right
  have prot : p.reference k (E ∩ Rc ⁻¹' Z) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_left)) h0
  have G := protected_null hk hgood hlegal hdep hmid h1 h3 X hr₀ hr₁ hρ Sx mE up down sub Z mZ hZ prot
  have hZim : Z ⊆ Rc '' E := fun r hr => by
    obtain ⟨x, hx, hxr⟩ := X.hRec r (hZ hr)
    exact ⟨x, hx, hxr⟩
  have red : ∀ᵐ u ∂fr k X.J₀ (redrawData k p (shields w)) X.D₀, (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (redrawData k p (shields w)) X.D₀ u).law k
        (redrawArcs k p X.J₀ X.J₁ w X.D₀ X.D₁ Z u) = 0 := by
    have := cmp {u | (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
      (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0} G Z mZ hZim
    filter_upwards [this] with u' hu' hK
    obtain ⟨u, hu, e, imp⟩ := hu' hK
    have hu0 : (box₀ X.J₀).box.crossing u ∈ (box₀ X.J₀).K →
        (sd k X.J₀ (base k p) X.D₀ u).law k (protArcs k p X.J₀ X.J₁ c X.D₀ X.D₁ Z u) = 0 := hu
    exact imp (hu0 (by rw [e]; exact hK))
  have onZ := redrawn_null hk X Z mZ red
  refine measure_mono_null (t := (E ∩ Rc ⁻¹' Z) ∪ (E ∩ Rc ⁻¹' X.Recᶜ)) (fun x hx => ?_)
    (measure_union_null onZ X.hRecN)
  by_cases hr : Rc x ∈ X.Rec
  · exact Or.inl ⟨hx.1, hx.2, hr⟩
  · exact Or.inr ⟨hx.1, hr⟩

end IGBlueprint.R11w.Jnu
