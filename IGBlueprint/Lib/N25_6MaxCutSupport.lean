import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N25_6FiberEvents

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1 N21_2

/-- At the strictly surviving histories the conditional record really
has the entire fixed earlier absolute prefix at every later level. -/
theorem maximal_cut_support {U : Window} {P : Measure (MaxPair U)} [IsProbabilityMeasure P]
    {p : Seed} {m : ℂ → ℝ} (hMax : Maximal p U m (exhauster U) P)
    (hEx : Exhausts U (exhauster U))
    (hAd : ∀ᵐ x∂P,∀ j,(x.1 j).admissibleTo (Ray.endTime U x.1 j))
    (hCont : ∀ᵐ x∂P,∀ j,x.1 j∈planeCont)
    (n : ℕ) (s : ℝ)
    {K : Kernel (ℝ×PlaneRay) (MaxPair U)} [IsMarkovKernel K]
    (hK : Given P (fun x=>levelCut U s n x.1) id K) :
    let R := fun x : MaxPair U=>levelCut U s n x.1
    ∀ᵐ y ∂(P.restrict (R ⁻¹' beforeLevel (exhauster U n))).map R,
      y.1=s ∧ y.2∈planeCont ∧
      ∀ᵐ x ∂K y,∀ i : ℕ,
        let j:=n+i
        let V:=exhauster U j
        x.1 j∈planeCont ∧ (x.1 j).stoppedAt V ∧
        s<(x.1 j).exitTime V ∧ (x.1 j).admissibleTo ((x.1 j).exitTime V) ∧
        (x.1 j).absolute s=y.2 := by
  intro R
  let E := beforeLevel (exhauster U n)
  have hRCont : ∀ᵐ x∂P,(R x).2∈planeCont := by
    filter_upwards [hCont] with x hx
    let t:=min s (Ray.endTime U x.1 n)
    have h := hx n
    change (x.1 n).absolute t∈planeCont
    exact ⟨⟨h.1.1.comp (continuous_const.min continuous_id),
      h.1.2.comp (continuous_const.min continuous_id)⟩,
      h.2.comp (continuous_const.min continuous_id)⟩
  have hFull := given_full_ae hK (hMax.2.1.and (hAd.and (hCont.and hRCont)))
  have hCode := given_concentrated_code hK measurable_historyCode
  have hRmap : (P.restrict (R ⁻¹' E)).map R ≪ P.map R :=
    Measure.absolutelyContinuous_of_le (Measure.map_mono_of_aemeasurable Measure.restrict_le_self hK.1)
  have hyCont : ∀ᵐ y∂P.map R,y.2∈planeCont :=
    (ae_map_iff hK.1 (measurable_snd measurableSet_planeCont)).2 hRCont
  have hyE : ∀ᵐ y∂(P.restrict (R ⁻¹' E)).map R,y∈E := by
    exact (ae_map_iff (hK.1.mono_measure Measure.restrict_le_self)
      (measurableSet_beforeLevel _)).2
      (ae_restrict_mem₀ (hK.1.nullMeasurableSet_preimage (measurableSet_beforeLevel _)))
  filter_upwards [hRmap.ae_le hFull,hRmap.ae_le hCode,hRmap.ae_le hyCont,hyE] with y hy hCode' hYC hYE
  have hSupport : ∀ᵐ x ∂K y,R x=y ∧ ∀ i : ℕ,
      let j:=n+i
      let V:=exhauster U j
      x.1 j∈planeCont ∧ (x.1 j).stoppedAt V ∧
      s<(x.1 j).exitTime V ∧ (x.1 j).admissibleTo ((x.1 j).exitTime V) ∧
      (x.1 j).absolute s=y.2 := by
    filter_upwards [hy,hCode'] with x hx hxc
    have hEq : R x=y := by
      have he:=congrArg historyDecode hxc
      rwa [historyDecode_code hx.2.2.2,historyDecode_code hYC] at he
    have hE : R x∈E:=hEq.symm ▸ hYE
    have hsurv := (levelCut_common hEx hx.1 hx.2.1 hx.2.2.1 (n:=n) (j:=n) le_rfl s).1.1 hE
    refine ⟨hEq,fun i=>?_⟩
    let j:=n+i
    have hCommon := levelCut_common hEx hx.1 hx.2.1 hx.2.2.1 (n:=n) (j:=j) (Nat.le_add_right _ _) s
    have hT := (ordered_absolute_record hEx hx.1 hx.2.1 (show n≤j from Nat.le_add_right _ _)).1
    have hs := hsurv.trans_le hT
    have hr := hCommon.2 hsurv
    have hprefix : (x.1 j).absolute s=y.2 := by
      have h' : levelCut U s j x.1=y := hr.trans hEq
      simpa [levelCut,min_eq_left hs.le] using congrArg Prod.snd h'
    exact ⟨hx.2.2.1 j,(hx.1 j).1,hs,hx.2.1 j,hprefix⟩
  have htime : y.1=s := by
    have hAE : ∀ᵐ x∂K y,y.1=s := by
      filter_upwards [hSupport] with x hx
      have hs : s<Ray.endTime U x.1 n := (hx.2 0).2.2.1
      have he := congrArg Prod.fst hx.1
      simpa [R,levelCut,min_eq_left hs.le] using he.symm
    exact Filter.eventually_const.1 hAE
  exact ⟨htime,hYC,hSupport.mono fun _ h=>h.2⟩

end IGBlueprint.Lib.N25_6
