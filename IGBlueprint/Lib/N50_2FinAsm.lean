import IGBlueprint.Lib.N50_2FinStp
import IGBlueprint.Lib.N57_2FinUnq
import IGBlueprint.Lib.N36_2FinWid

/-!
# Node 50.2: the assembly

`banks_of`: the banks of one path are unique. `sampled_of`: from the space of plane fields to each sample space. `host_of`: the clauses of
`actual` from the steps. `statement_of`: the node from the steps, the inputs and 49.5.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N36_2Fin (Two flw per exists_pull)

variable {K : ℝ} {u : ℂ} {g : HField} {Z : BankPair} {d : Host} {F : SphereMap} {C : Chamber}

/-! ### One field -/

/-- **The banks of the path are unique.** -/
theorem banks_of (h : properShape K .bare u g Z) : Z = geometricBanks K .bare u g := by
  have h' : properShape K .bare u g (geometricBanks K .bare u g) := Classical.epsilon_spec ⟨Z, h⟩
  obtain ⟨h1, -, -, -, ⟨h2, h3, -⟩, -⟩ := h
  obtain ⟨-, -, -, -, ⟨h2', h3', -⟩, -⟩ := h'
  exact N57_2Fin.banks_eq h2 h2' rfl rfl h1.2.1 (h3.trans h3'.symm)

theorem cum_one {x ρ r : ℝ} : (∑ i : Fin [(x, ρ)].length, if |([(x, ρ)].get i).1| ≤ r then ([(x, ρ)].get i).2 else 0) =
    if |x| ≤ r then ρ else 0 := by simp

/-- **The word of the common disk** has two intervals on each side. -/
theorem four_of (d : Host) : fourIntervals d.K (word d) := by
  intro s
  refine ⟨|depth d s|, abs_nonneg _, fun x _ => ?_⟩
  have h : (word d).cum s x = if |depth d s| ≤ x then crit d.K else 0 := by
    cases s <;> exact cum_one
  rw [h]
  by_cases h1 : |depth d s| ≤ x
  · rw [ite_eq_left h1, ite_eq_right (not_lt.2 h1)]
  · rw [ite_eq_right h1, ite_eq_left (not_le.1 h1)]

/-- **The host**, from what the steps give for one field. -/
theorem host_of (hc : d.clean) (hS : Site d) (hr : resolved d) (hF : Fra d F C) {a : ℂ → ℝ}
    (ha : Lift H (localCoord (coverIn d.q ∘ F)) a) (he : coordField hWin (localCoord (coverIn d.q ∘ F)) a (chi d.K) d.g = field d)
    (hP : Chd d F C) (hB : Bnd d C Z) : ∃ A : IntersectionHost, A.host = d ∧ actual A d.K d.q d.g := by
  have hZ : Z = IGBlueprint.geometricBanks d.K .bare d.q d.g := banks_of hB.shape
  have hsub : C.U ⊆ half := by
    obtain ⟨z, hz, e⟩ := hF.comp
    rw [e]
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have h0 : pt 0 ∉ C.U := fun h => by
    obtain ⟨z, hz, e⟩ := hsub h
    have : z = 0 := OnePoint.coe_injective e
    rw [this] at hz
    exact lt_irrefl (0:ℝ) hz
  refine ⟨⟨d, C, word d, a⟩, rfl, F, rfl, hc, hr, rfl, rfl, hS.q_eq, hS.z_mem, hS.u_mem, hF.comp, hF.bij, hF.eq, ?_, hP.first, hP.pos,
    rfl, he, hsub, h0, hF.strip, ha, hr.2.2.2.2.2.1.1, four_of d, ?_, ?_, hP.last, ?_⟩
  · exact hF.enter.trans hB.shape.1.2.1.symm
  · rw [he]; exact hP.piece
  · rw [← hZ]; exact hB.leave
  · intro T hT
    rw [← hZ] at hT
    exact hB.disks T hT

/-! ### The samples -/

/-- Rays from each list of labels. -/
theorem exists_rays (hK : narrow K) {z : ℕ → ℂ} (hz : DenseRange z) : ∃ L R, Rays K z L R := by
  have hk := flw hK.1
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  choose L a b c using fun i => N28_4Fin.exists_sample (good hk) hF (z i) (π/2)
  choose R a' b' c' using fun i => N28_4Fin.exists_sample (good hk) hF (z i) (-π/2)
  exact ⟨L, R, hz, fun i => ⟨N34_5Fin.smp_of hk (b i), N34_5Fin.smp_of hk (b' i)⟩⟩

/-- **From the plane fields to each sample space.** -/
theorem sampled_of (hK : narrow K) (H : ∀ z L R, Rays K z L R → Cln K z L R fun d => ∃ A : IntersectionHost, A.host = d ∧ actual A d.K d.q d.g) :
    sampledHosts K := by
  intro Ω _ P B hB
  have hk := flw hK.1
  obtain ⟨hP, z, hz, hl, hr⟩ := hB
  have h0 : ∀ i (s : Side), ∃ A₀, IGBlueprint.Lib.N32_3Fin.Smp (dual K) (z i) s.opp.θ A₀ ∧ HasLawOn P (fun x => (B x).h) (plaw (sd (dual K))) ∧
      ∀ᵐ x ∂P, (B x).ray i s = A₀ ((B x).h) := fun i s => exists_pull hk (hr i s)
  choose A a1 a2 a3 using h0
  have t1 : Side.right.opp.θ = π/2 := by simp [Side.opp, Side.θ, Side.sign]
  have t2 : Side.left.opp.θ = -π/2 := by simp [Side.opp, Side.θ, Side.sign]
  have hT : Rays K z (fun i => A i .right) (fun i => A i .left) := ⟨hz, fun i => ⟨t1 ▸ a1 i .right, t2 ▸ a1 i .left⟩⟩
  filter_upwards [ae_of_ae_map (a2 0 .right).1 (by rw [(a2 0 .right).2]; exact H z _ _ hT), ae_all_iff.2 fun i => (a3 i .left).and (a3 i .right)]
    with x h1 h2 i j
  have e : B x = lst z (fun i => A i .right) (fun i => A i .left) (B x).h := by
    have e1 : (B x).ray = (lst z (fun i => A i .right) (fun i => A i .left) (B x).h).ray := by
      funext i s
      cases s
      · exact (h2 i).1
      · exact (h2 i).2
    calc B x = ⟨(B x).label, (B x).h, (B x).ray⟩ := rfl
      _ = _ := by rw [hl x, e1]; rfl
  have h3 := h1 i j
  rw [hst, ← e] at h3
  exact h3

/-! ### The node -/

/-- What the steps give for one host. -/
def Hst (d : Host) : Prop := Site d ∧ resolved d ∧ ∃ F C, Fra d F C ∧ Chd d F C ∧ ∃ Z, Bnd d C Z

theorem hst_ae (S : All) (I : Inp) : Every Hst := by
  intro K z L R hK hR
  filter_upwards [S.site I K z L R hK hR, S.res I K z L R hK hR, S.path I K z L R hK hR, S.band I K z L R hK hR] with h a b c e i j hc
  obtain ⟨F, C, hF⟩ := S.cov _ hK hc (a i j hc) (b i j hc)
  exact ⟨a i j hc, b i j hc, F, C, hF, c i j hc F C hF, e i j hc F C hF (c i j hc F C hF)⟩

/-- The banks of one field, with their first parts. -/
def Bks (K : ℝ) (q : ℂ) (g : HField) : Prop := ∃ Z, properShape K .bare q g Z ∧ Stems K q g

theorem bks_ae (S : All) (I : Inp) : Every fun d => Bks d.K d.q d.g := by
  intro K z L R hK hR
  filter_upwards [hst_ae S I K z L R hK hR, S.stem I K z L R hK hR] with h a f i j hc
  obtain ⟨-, -, F, C, hF, hP, Z, hZ⟩ := a i j hc
  exact ⟨Z, hZ.shape, f i j hc Z hZ.shape⟩

theorem bks_typ (S : All) (I : Inp) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hK : narrow K) (hR : Rays K z L R) :
    Cln K z L R fun d => ∀ᵐ g ∂Word.bare.field K, Bks K d.q g := by
  refine S.typ I K (Bks K) hK (fun z L R hR => ?_) z L R hR
  filter_upwards [bks_ae S I K z L R hK hR] with h a i j hc
  exact a i j hc

theorem geo_ae (S : All) (I : Inp) : Every fun d => liftedGeometry d.K .bare d.q := by
  intro K z L R hK hR
  filter_upwards [bks_typ S I hK hR, S.site I K z L R hK hR] with h a b i j hc
  have h1 : ∀ᵐ g ∂Word.bare.field K, ∃ Z, properShape K .bare (hst K z L R h i j).q g Z := (a i j hc).mono fun g ⟨Z, hZ, _⟩ => ⟨Z, hZ⟩
  exact S.meas I.h353 K _ hK (b i j hc).q_mem h1

/-- **The banks at the targets of the hosts.** -/
theorem early_ae (S : All) (I : Inp) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hK : narrow K) (hR : Rays K z L R) :
    Cln K z L R fun d => earlyBanks K .bare d.q := by
  filter_upwards [bks_typ S I hK hR, geo_ae S I K z L R hK hR, S.law I (geo_ae S I) K z L R hK hR] with h a b c i j hc
  refine ⟨b i j hc, c i j hc, ?_⟩
  filter_upwards [a i j hc] with g ⟨Z, hZ, hs⟩
  have e := banks_of hZ
  rw [e] at hZ
  exact ⟨hZ.2.2.2.2.1.1, S.back _ _ hZ.2.2.2.2.1.1, hs⟩

/-- **The banks at each target.** -/
theorem early_all (S : All) (I : Inp) (h49 : Dev49_5) (hK : narrow K) (hu : u ∈ H) : earlyBanks K .bare u := by
  obtain ⟨z, hz, h6⟩ := S.ex I K (earlyBanks K .bare) hK fun z L R hR => early_ae S I hK hR
  by_cases h : u ∈ range z
  · obtain ⟨i, rfl⟩ := h; exact h6 i
  · obtain ⟨A, hA⟩ := S.tail I K z u hK hz hu h h6
    exact (h49 K .bare z u hK (Or.inl rfl) hz hu A h6 (Or.inr hA)).1

theorem act_ae (S : All) (I : Inp) : Every fun d => ∃ A : IntersectionHost, A.host = d ∧ actual A d.K d.q d.g := by
  intro K z L R hK hR
  filter_upwards [hst_ae S I K z L R hK hR] with h a i j hc
  obtain ⟨hS, hr, F, C, hF, hP, Z, hB⟩ := a i j hc
  obtain ⟨α, ha, he⟩ := S.fld _ F C hK hc hS hr hF
  exact host_of hc hS hr hF ha he hP hB

/-- **The assembly.** -/
theorem statement_of (S : All) (I : Inp) (h49 : Dev49_5) : Statement := by
  intro K u hK hu
  have h7 : ∀ u ∈ H, earlyBanks K .bare u := fun u hu => early_all S I h49 hK hu
  have h8 : sampledHosts K := sampled_of hK fun z L R hR => by
    filter_upwards [act_ae S I K z L R hK hR] with h a i j hc
    exact a i j hc
  exact ⟨h7 u hu, h8, S.last I K hK h7 h8 u hu⟩

end IGBlueprint.Lib.N50_2Fin
