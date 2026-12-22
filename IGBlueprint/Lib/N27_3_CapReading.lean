import IGBlueprint.Lib.N27_3_CapArm
import IGBlueprint.Lib.N27_3_CapWindows
import IGBlueprint.Lib.N27_3_CapReads
import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N4_1Seg

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! Node 27.3, part E: countably many tests read both arms of the gate. The hypothesis `hown` says
that each arm is read by its own opening and by a gate launch, through record-measurable
transition maps. -/

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem capReading_of_ownArm (hk : flowing k) (ho : OwnTests k)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ)
    (hown :
    ∃ F : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℂ, ∃ A : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℝ,
      (∀ i n, Measurable fun q : Store d.U × ℂ => F i n q.1 q.2) ∧
      (∀ i n, Measurable fun q : Store d.U × ℂ => A i n q.1 q.2) ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ (e : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℂ),
            (∀ i, PreTrack H (fun w => K.m (R x, w)) (spot sw i)
              (Passage.ray d.U (z i) (γ x i) k (θ i)) ((c i).1 : ℝ) (e i) (p i)) →
            ∀ i : Fin 2, ∃ N ∈ listedNests, ∃ n : ℚ × ℚ, ∃ m : ℕ, ∃ r₀ x₀ : ℚ,
              let U := around d.U (z i)
              let q := Seed.flow k 0 0
              let b := γ x i m
              let o : Opening := ⟨b.lifted q.ρ ((c i).1), ⟨n.1, n.2⟩, r₀, x₀⟩
              let y := o.fromExit N q ((c i).1) (b, moveField U (z i) (θ i * q.σ) (h x))
              (((((c i).1 : ℚ)) : ℝ) < Ray.endTime U (γ x i) m ∧ o.usable N ∧ o.unforced ∧
                baseLaunch.matchesOn N k o.model ∧
                MapsTo (localCoord (b.inv ((c i).1)) ∘ o.f)
                  (closure (points N.outer.inside)) (points (exhauster U m))) ∧
              ∃ B : Launch,
                B.word = (armGate k sw θ j).steps.word k (spot sw i) (θ i - fullTurn * j i) ∧
                B.valid N ∧ baseLaunch.matchesOn N k B ∧
                EqOn (F i n (R x)) (localCoord B.embed) (points N.middle.inside) ∧
                EqOn (A i n (R x)) B.arg (points N.middle.inside) ∧
                (∀ v ∈ closure (onSphere N.outer.inside), value v ∈ QuantumZipper.Hbar ∧
                  Tendsto (fun w => pt (F i n (R x) w)) (𝓝[IGBlueprint.H] (value v))
                    (𝓝 (B.embed v))) ∧
                (∃ C : Set ℂ, IsCompact C ∧
                  C ⊆ H ∪ Complex.ofReal '' Ioo (spot sw i - ρ' i) (spot sw i + ρ' i) ∧
                  MapsTo (fun w => localCoord B.embed w + (spot sw i : ℂ))
                    (points N.middle.inside) C ∧
                  MapsTo (p i) (Icc ((c i).1 : ℝ) (e i)) C) ∧
                (∃ l : ℂ → ℝ,
                  (∀ w ∈ points N.middle.inside,
                    l w = K.arg (R x, localCoord B.embed w + (spot sw i : ℂ)) + B.arg w
                      + (j i : ℝ) * fullTurn) ∧
                  y.2 = pullAdd N.middle.inside
                    (fun w => K.m (R x, localCoord B.embed w + (spot sw i : ℂ)))
                    (fun w => θ i * chi k - chi k * l w) (restrictField V (h x))) ∧
                ∀ cv : Curve, cv.start = pt 0 → cv.trace ⊆ closure half →
                  B.segment N cv = y.1 →
                  (initialArc (p i) ((c i).1 : ℝ) (e i)).Prefix
                    (cv.map (translate (spot sw i)))) :
    ∃ 𝒯 : Set (Window × Set (Store d.U × HField)), 𝒯.Countable ∧
      (∀ t ∈ 𝒯, t.1 ≤ hWin ∧ IsConnected (points t.1) ∧ IsCompact (closure (points t.1)) ∧
        MeasurableSet t.2) ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ (e : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℂ),
            (∀ i, PreTrack H (fun w => K.m (R x, w)) (spot sw i)
              (Passage.ray d.U (z i) (γ x i) k (θ i)) ((c i).1 : ℝ) (e i) (p i)) →
            ∃ t ∈ 𝒯, NearSpots t.1 sw ρ' ∧
              (∀ i, MapsTo (p i) (Ioc ((c i).1 : ℝ) (e i)) (points t.1)) ∧
              (∀ᵐ H' ∂(armGate k sw θ j).steps.law, (R x, H') ∈ t.2) ∧
              ∀ H', (R x, H') ∈ t.2 →
                restrictField t.1 H' = coordField t.1 (fun w => K.m (R x, w))
                  (fun w => K.arg (R x, w)) (chi k) (restrictField V (h x)) →
                (initialArc (p 0) ((c 0).1 : ℝ) (e 0)).Prefix
                    ((armGate k sw θ j).steps.line k (armGate k sw θ j).x
                      (armGate k sw θ j).α H') ∧
                  (initialArc (p 1) ((c 1).1 : ℝ) (e 1)).Prefix
                    ((armGate k sw θ j).steps.line k (armGate k sw θ j).y
                      (armGate k sw θ j).β H') := by
  obtain ⟨F, A, hFm, hAm, hown⟩ := hown
  obtain ⟨𝒲, h𝒲c, h𝒲, hwin⟩ := spot_windows sw
  choose G hGm hGt hGs using fun N : listedNests => ho N.1 (valid_of_listed N.2)
  have hsv : (armGate k sw θ j).steps.valid := (armGate_valid k sw θ j).1
  choose E hEm hE using fun (i : Fin 2) (n : ℚ × ℚ) (N : listedNests) =>
    arm_test hk hsv (spot sw i) (θ i - fullTurn * j i) (valid_of_listed N.2)
      (hFm i n) (hAm i n) (hGm N) (hGt N)
  have : Countable listedNests := countable_listedNests.to_subtype
  have : Countable 𝒲 := h𝒲c.to_subtype
  refine ⟨range fun q : 𝒲 × ((ℚ × ℚ) × listedNests) × ((ℚ × ℚ) × listedNests) =>
    ((q.1 : Window), E 0 q.2.1.1 q.2.1.2 ∩ E 1 q.2.2.1 q.2.2.2), countable_range _, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨h1, h2, h3⟩ := h𝒲 _ q.1.2
    exact ⟨h1, h2, h3, (hEm _ _ _).inter (hEm _ _ _)⟩
  -- the own tests hold simultaneously for all countably many codes
  have htest : ∀ᵐ x ∂P, ∀ (i : Fin 2) (N : listedNests) (n : ℚ × ℚ) (m : ℕ) (r₀ x₀ : ℚ),
      let U := around d.U (z i)
      let q := Seed.flow k 0 0
      let b := γ x i m
      let o : Opening := ⟨b.lifted q.ρ ((c i).1), ⟨n.1, n.2⟩, r₀, x₀⟩
      let y := o.fromExit N.1 q ((c i).1) (b, moveField U (z i) (θ i * q.σ) (h x))
      (((((c i).1 : ℚ)) : ℝ) < Ray.endTime U (γ x i) m → o.usable N.1 → o.unforced →
        baseLaunch.matchesOn N.1 k o.model →
        MapsTo (localCoord (b.inv ((c i).1)) ∘ o.f)
          (closure (points N.1.outer.inside)) (points (exhauster U m)) →
        G N y.2 = y.1) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun N => ae_all_iff.2 fun n =>
      ae_all_iff.2 fun m => ae_all_iff.2 fun r₀ => ae_all_iff.2 fun x₀ => ?_
    have hn := valid_of_listed N.2
    have hbv : baseLaunch.valid N.1 := N4_6.idLaunch_valid hn N4_6.ready_bare
    have hT : ∀ᵐ y ∂baseLaunch.experiment N.1 k, y ∈ {y : Curve × Fld N.1.middle.inside |
        G N y.2 = y.1} := by
      have hm : MeasurableSet {y : Curve × Fld N.1.middle.inside | G N y.2 = y.1} :=
        measurableSet_eq_fun ((hGm N).comp measurable_snd) measurable_fst
      refine (ae_map_iff (N4_1.experiment_aemeasurable hn hbv hk.1) hm).2 ?_
      exact hGt N baseLaunch hbv (N4_6.idLaunch_matches N.1 k Word.bare)
    filter_upwards [hGs N d P z θ h γ hF i ((c i).1) m ⟨n.1, n.2⟩
      (r₀ : ℝ) (x₀ : ℝ) _ hT] with x hx
    intro U q b o y h1 h2 h3 h4 h5
    exact (hx h1 h2 h3 h4 h5).1
  filter_upwards [hown, htest] with x hx htx
  intro hreg hend hR htip hord ρ' hfl e p hp
  have h1 := hx hreg hend hR htip hord ρ' hfl e p hp
  choose N hN n m r₀ x₀ hcond B hBw hBv hBm hBF hBA hBt hC hread hpre using h1
  choose C hCk hCs hCm hCp using hC
  have hρ0 : ∀ i, 0 < ρ' i := fun i => (hfl i).1.1
  obtain ⟨W, hW𝒲, hCW, hnear⟩ := hwin ρ' hρ0 (C 0 ∪ C 1) ((hCk 0).union (hCk 1)) (by
    have hi : ∀ i, C i ⊆ H ∪ ⋃ i, Complex.ofReal '' Ioo (spot sw i - ρ' i) (spot sw i + ρ' i) :=
      fun i => (hCs i).trans (union_subset_union_right _
        (subset_iUnion (fun i => Complex.ofReal '' Ioo (spot sw i - ρ' i) (spot sw i + ρ' i)) i))
    exact union_subset (hi 0) (hi 1))
  have hCi : ∀ i, C i ∩ H ⊆ points W := fun i =>
    (inter_subset_inter_left _ (by
      fin_cases i
      exacts [subset_union_left, subset_union_right])).trans hCW
  -- the arms and the middle caps lie in the window
  have hpW : ∀ i, MapsTo (p i) (Ioc ((c i).1 : ℝ) (e i)) (points W) := fun i t ht =>
    hCi i ⟨hCp i (Ioc_subset_Icc_self ht), (hp i).2.2.2.2.2.1 ht⟩
  refine ⟨_, ⟨(⟨W, hW𝒲⟩, (n 0, ⟨N 0, hN 0⟩), (n 1, ⟨N 1, hN 1⟩)), rfl⟩, hnear, hpW, ?_, ?_⟩
  · have hfull : ∀ i, ∀ᵐ H' ∂(armGate k sw θ j).steps.law, (R x, H') ∈ E i (n i) ⟨N i, hN i⟩ :=
      fun i => (hE i (n i) ⟨N i, hN i⟩ (R x) (B i) (hBw i) (hBv i) (hBm i) (hBF i) (hBA i)
        (hBt i)).1
    filter_upwards [hfull 0, hfull 1] with H' h0 h1
    exact ⟨h0, h1⟩
  intro H' hH' hres
  have hW1 := (h𝒲 _ hW𝒲).1
  have harm : ∀ i, (initialArc (p i) ((c i).1 : ℝ) (e i)).Prefix
      ((armGate k sw θ j).steps.line k (spot sw i) (θ i - fullTurn * j i) H') := by
    intro i
    have hmem : (R x, H') ∈ E i (n i) ⟨N i, hN i⟩ := by
      fin_cases i
      exacts [hH'.1, hH'.2]
    obtain ⟨hstart, htrace, htst⟩ := (hE i (n i) ⟨N i, hN i⟩ (R x) (B i) (hBw i) (hBv i)
      (hBm i) (hBF i) (hBA i) (hBt i)).2 H' hmem
    have hn := valid_of_listed (hN i)
    obtain ⟨l, hl, hy⟩ := hread i
    have hUm : points (N i).middle.inside ⊆ points (N i).outer.inside := fun w hw => by
      obtain ⟨w', hw', e⟩ := hn.2.2.2.2.2.2.1 ⟨w, hw, rfl⟩
      exact (OnePoint.coe_injective e) ▸ hw'
    have hhalf : ∀ w ∈ points (N i).middle.inside,
        (B i).embed (pt w) = pt (localCoord (B i).embed w) ∧ localCoord (B i).embed w ∈ H := by
      intro w hw
      obtain ⟨u, hu, e⟩ := (hBv i).2.2.2.2.1 ⟨w, hUm hw, rfl⟩
      have hlc : localCoord (B i).embed w = u := by
        show value ((B i).embed (pt w)) = u
        rw [← e]
        rfl
      exact ⟨by rw [hlc]; exact e.symm, hlc ▸ hu⟩
    have hmid : MapsTo (fun w => localCoord (B i).embed w + (spot sw i : ℂ))
        (points (N i).middle.inside) (points W) := by
      intro w hw
      have hmidH : localCoord (B i).embed w + (spot sw i : ℂ) ∈ H := by
        show 0 < (localCoord (B i).embed w + (spot sw i : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]
        exact (hhalf w hw).2
      exact hCi i ⟨hCm i hw, hmidH⟩
    have hwr := window_read hn (hBv i) hW1 k (spot sw i) (θ i - fullTurn * j i) hmid H'
    have hdiff : DifferentiableOn ℂ (fun w => localCoord (B i).embed w + (spot sw i : ℂ))
        (points (N i).middle.inside) :=
      ((hBv i).2.2.2.2.2.2.1.mono hUm).add_const _
    have hinj : InjOn (fun w => localCoord (B i).embed w + (spot sw i : ℂ))
        (points (N i).middle.inside) := by
      intro u hu v hv e
      have e' : localCoord (B i).embed u = localCoord (B i).embed v := add_right_cancel e
      have he : (B i).embed (pt u) = (B i).embed (pt v) := by
        rw [(hhalf u hu).1, (hhalf v hv).1, e']
      exact OnePoint.coe_injective ((hBv i).2.2.2.1 (subset_closure ⟨u, hUm hu, rfl⟩)
        (subset_closure ⟨v, hUm hv, rfl⟩) he)
    have hlift : Lift (points (N i).middle.inside)
        (fun w => localCoord (B i).embed w + (spot sw i : ℂ)) (B i).arg := by
      refine ⟨(hBv i).2.2.2.2.2.2.2.1.1.mono hUm, fun w hw => ?_⟩
      rw [deriv_add_const]
      exact (hBv i).2.2.2.2.2.2.2.1.2 w (hUm hw)
    have hchart := K.chart (R x)
    have hWH : points W ⊆ H := hW1
    have hKV : MapsTo (fun w => K.m (R x, w)) (points W) (points V) := by
      intro w hw
      have h1 := hchart.2.1.mapsTo (hWH hw)
      have h2 : reportDomain z c U' a ρ (R x) ⊆ points U' := by
        unfold reportDomain
        split_ifs
        exacts [(connectedComponentIn_subset _ _).trans diff_subset, ha]
      exact hUV (subset_closure (h2 h1))
    have hcal := calibrated_read (U := V) (W := W) (V := (N i).middle.inside)
      (f := fun w => K.m (R x, w)) (a := fun w => K.arg (R x, w))
      (t := fun w => K.m (R x, localCoord (B i).embed w + (spot sw i : ℂ)))
      (g := fun w => localCoord (B i).embed w + (spot sw i : ℂ)) (d := (B i).arg) (l := l)
      (hchart.1.mono hWH) (hchart.2.1.injOn.mono hWH) hKV
      ⟨hchart.2.2.1.1.mono hWH, fun w hw => hchart.2.2.1.2 w (hWH hw)⟩
      hdiff hinj hmid hlift (fun w _ => rfl) (j i)
      (fun w hw => hl w hw) k (θ i) (restrictField V (h x))
    have hfield : (B i).localField (N i) k
        (pullAdd hWin (fun w => w + (spot sw i : ℂ))
          (fun _ => (θ i - fullTurn * j i) * chi k) H') =
        ((⟨(γ x i (m i)).lifted (Seed.flow k 0 0).ρ ((c i).1), ⟨(n i).1, (n i).2⟩,
          r₀ i, x₀ i⟩ : Opening).fromExit (N i) (Seed.flow k 0 0) ((c i).1)
          (γ x i (m i), moveField (around d.U (z i)) (z i)
            (θ i * (Seed.flow k 0 0).σ) (h x))).2 := by
      rw [hwr, hres, hy, ← hcal, mul_comm fullTurn]
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcond i
    have hG := htx i ⟨N i, hN i⟩ (n i) (m i) (r₀ i) (x₀ i) c1 c2 c3 c4 c5
    rw [← hfield] at hG
    exact hpre i _ hstart htrace (htst.symm.trans hG)
  have g := gateOf_spot k sw (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)
  constructor
  · rw [show (armGate k sw θ j).x = spot sw 0 from g.1]
    exact harm 0
  · rw [show (armGate k sw θ j).y = spot sw 1 from g.2]
    exact harm 1

end IGBlueprint.Lib.N27_3
