import IGBlueprint.Lib.N11_4Sgc
import IGBlueprint.Lib.N11_4SdgTop

/-! # Node 11.4, the walk side: `GoodStepW` without `CodeStep`

The assembly of `N11_4SdgKer`, `N11_4SdgTop` with the theorem `codeStepB` (valid box) in place of the hypothesis `CodeStep`, which is false as it stands.
In `goodStepW` the far box is valid by `box_ok`. `goodStepW_of`: **`GoodStepW` from `EnvStep`, `SeeStep`, `OffStep`, `DetStep`, `LawStep`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY view_good res_view mem_goodV pre_good meas_resX meas_resY mCut_closed)
open IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N3_2 (BankMap fillChart)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ}

/-- **The law of the arrival is a kernel**, as `arrival_ker`, with `codeStepB`. -/
theorem arrival_kerB (H4 : DetStep) (hk : ordinary Φ.k) (hB : Φ.F₁.F.box.valid) (hT : Φ.F₁.F.outer.valid) (t : Side) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] {V : Set Y} {w : Y → Wall} {φ : Y → SphereMap} {f : Y × Sph → Sph} (hV : Ana V) (mw : Measurable w) (mf : Measurable f)
    (h : ∀ v ∈ V, (w v).valid ∧ Cht (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half)) :
    Ana (comes Φ t V w φ) ∧ ∃ κ : Kernel (Y × Curve) Curve, IsFiniteKernel κ ∧
      ∀ v ∈ V, ∀ P c z b d, Under t (w v) (φ v) Φ P c z b d → κ (v, P) = N11_4Sda.awl Φ d := by
  have aR := codeStepB Φ hk hB t Y V w φ f hV mw mf h
  have aB : Ana (comes Φ t V w φ) := by
    convert aR.proj using 1
    ext ⟨v, P⟩
    exact ⟨fun ⟨h1, c, z, b, d, h2⟩ => ⟨(d.w, bk d.f), h1, c, z, b, d, h2, rfl, rfl⟩, fun ⟨_, h1, c, z, b, d, h2, _, _⟩ => ⟨h1, c, z, b, d, h2⟩⟩
  refine ⟨aB, ?_⟩
  let d₀ : comes Φ t V w φ → ChordData := fun x => x.2.2.choose_spec.choose_spec.choose_spec.choose
  have hd₀ : ∀ x : comes Φ t V w φ, ∃ c z b, Under t (w x.1.1) (φ x.1.1) Φ x.1.2 c z b (d₀ x) := fun x =>
    ⟨_, _, _, x.2.2.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let o : comes Φ t V w φ → Word × BankMap := fun x => ((d₀ x).w, bk (d₀ x).f)
  have mo : Measurable o := by
    refine N11_4Rfc.meas_graph aB (R := {p : comes Φ t V w φ × (Word × BankMap) | p.1.1.1 ∈ V ∧ ∃ c z b d,
      Under t (w p.1.1.1) (φ p.1.1.1) Φ p.1.1.2 c z b d ∧ p.2.1 = d.w ∧ p.2.2 = bk d.f})
      (aR.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)) fun x p => ⟨?_, ?_⟩
    · rintro ⟨hv, c, z, b, d, hu, e1, e2⟩
      obtain ⟨c', z', b', hu'⟩ := hd₀ x
      obtain ⟨a1, a2⟩ := under_dom H4 hk (h _ hv).1 (h _ hv).2.1 hu' hu
      exact Prod.ext (e1.trans a1) (e2.trans (N8_1Fin.bk_congr a2))
    · rintro rfl
      obtain ⟨c', z', b', hu'⟩ := hd₀ x
      exact ⟨x.2.1, c', z', b', _, hu', rfl, rfl⟩
  obtain ⟨B, mB, hB⟩ : ∃ B : Y × Curve → Word × BankMap, Measurable B ∧ o = B ∘ Subtype.val := Measurable.exists_eq_measurable_comp mo
  have h1 : ∀ x (hx : x ∈ comes Φ t V w φ), B x = o ⟨x, hx⟩ := fun x hx => (congrFun hB ⟨x, hx⟩).symm
  let g : Y × Curve → ChordData := fun x => ⟨(B x).1, fillChart (B x).2⟩
  have hg : ∀ x (hx : x ∈ comes Φ t V w φ), (g x).w = (d₀ ⟨x, hx⟩).w ∧ EqOn (g x).f (d₀ ⟨x, hx⟩).f (closure half) := fun x hx => by
    obtain ⟨c, z, b, hu⟩ := hd₀ ⟨x, hx⟩
    refine ⟨congrArg Prod.fst (h1 x hx), fun p hp => ?_⟩
    show fillChart (B x).2 p = _
    rw [h1 x hx]; exact fill_bk (under_good hu).2.1.2 hp
  have F : N11_4Rgd.ChordFam (comes Φ t V w φ) fun x => zoomData Φ.J₁.e (ht Φ) (g x) := by
    refine N11_4Rgd.ChordFam.zoom ⟨aB, fun x hx => ?_, ⟨fun x => (B x).1, measurable_fst.comp mB, fun _ _ => rfl⟩,
      ⟨fun p => fillChart (B p.1).2 p.2, N11_4Rgd.meas_fill.comp (((measurable_snd.comp mB).comp measurable_fst).prodMk measurable_snd),
        fun _ _ _ _ => rfl⟩⟩ _ _
    obtain ⟨c, z, b, hu⟩ := hd₀ ⟨x, hx⟩
    exact N11_4Gate.good_congr (hg x hx).1 (hg x hx).2 (under_good hu)
  obtain ⟨κ, fκ, hκ⟩ := F.arrival hk hT
  refine ⟨κ, fκ, fun v hv P c z b d hu => ?_⟩
  have hx : (v, P) ∈ comes Φ t V w φ := ⟨hv, c, z, b, d, hu⟩
  obtain ⟨c', z', b', hu'⟩ := hd₀ ⟨_, hx⟩
  obtain ⟨a1, a2⟩ := under_dom H4 hk (h _ hv).1 (h _ hv).2.1 hu hu'
  rw [hκ _ hx]
  exact awl_congr hk (under_good hu) ((hg _ hx).1.trans a1) fun p hp => ((hg _ hx).2 hp).trans (a2 hp)

theorem exists_bedB (E : EnvStep) (S : SeeStep) (D : DetStep) (hk : ordinary Φ.k) (hp : Φ.p.valid)
    (h1 : Φ.p.one = none) (G : Geo Φ) (hD : 40 * Φ.L < Φ.D) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm)
    (hb : Boxed Φ.i Φ.b Φ.u) : ∃ T G₀ w φ κ₀, Bed Φ T G₀ w φ κ₀ := by
  obtain ⟨G₀, w, φ, f, aG₀, mw, mf, hE, hBed⟩ := E Φ hk hp h1 G hD
  obtain ⟨T, aT, hT, hSeen⟩ := S Φ Dm hk hp h1 G hD B₁ ok hb
  have bed : ∀ v ∈ goodV Φ G₀, BedOf Φ (resX v) (resY Φ.i v) (w v) (φ v) ∧ EqOn (φ v) (fun p => f (v, p)) (closure half) := fun v hv => by
    have h := hBed _ _ hv.2.2.1 hv.1 hv.2.1 (res_dummy v)
    rwa [view_good hv] at h
  obtain ⟨aC, κ₀, fκ, hκ⟩ := arrival_kerB (Φ := Φ) D hk (box_ok B₁ hb).2.1 (box_ok B₁ hb).1 (sd Φ) (ana_goodV G aG₀) mw mf fun v hv =>
    ⟨(bed v hv).1.valid, (bed v hv).1.cht, (bed v hv).2⟩
  exact ⟨T, G₀, w, φ, κ₀, hE, fun x y a b c d => (hBed x y a b c d).1, aT, hT, hSeen, aC, fκ, hκ⟩

/-- **`GoodStepW` from its five other parts**, for both walks: `CodeStep` is not needed any more. -/
theorem goodStepW_of {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (E : EnvStep) (S : SeeStep) (O : OffStep)
    (D : DetStep) (L : LawStep) : GoodStepW i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL A hA J₀ J₁ hB₀ hB₁ s hb
  refine ⟨80 * L₀, fun Cp D' D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ le_rfl ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L₀ ≤ D' := ok.deep
    show 40 * L₀ < D'
    linarith
  obtain ⟨T, G₀, w, φ, κ₀, X⟩ := exists_bedB (Φ := Φ) E S D hk hp h1 G hD hB₁ ok hb
  have := X.fin
  exact ⟨κ₀.comap rd meas_rd, goods Φ T (goodV Φ G₀) w φ, inferInstance, X.anaT.inter (X.anaC.preimage meas_rd),
    X.laws O L hk hp G hD hB₀ hB₁ ok hb, X.place hk hB₁.at_⟩

end IGBlueprint.Lib.N11_4Sgc
