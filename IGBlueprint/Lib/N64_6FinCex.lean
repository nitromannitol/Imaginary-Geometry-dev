import IGBlueprint.Lib.N64_6FinCst
import IGBlueprint.Lib.N57_2FinSep

/-!
# Node 64.6: each valid cell of a pair of banks in the half-plane has a normalized code

`code_ex`: the chart, the lift of the secants and the lift of the derivative of a valid cell make a code which is related to the banks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {n : ℕ} {Z : BankPair} {C : Chamber} {u : ℂ} {w : Word} {d : RoundCell} {X : Curve}

/-- The boundary of the chart of a cell is on the banks and avoids the pole. -/
theorem wall_ex (hs' : ∀ s, (Z s).Simple) (hend : ∀ s, (Z s).run 1 = pole) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (s : Side) {x : ℝ} (hx : 0 ≤ s.sign * x) :
    d.f (realPt x) ∈ (Z s).trace ∧ d.f (realPt x) ≠ pole := by
  have hs := hs' s
  obtain ⟨l, hl, e, he, hle, e1, -, e3⟩ := N47_2Fin.edge_times hs hC
  have hfin := hend s
  have key : ∀ r ∈ Ico l e, (Z s).run r ∈ (Z s).trace ∧ (Z s).run r ≠ pole := fun r hr => by
    have hrI : r ∈ unitInterval := ⟨hl.1.trans hr.1, hr.2.le.trans he.2⟩
    refine ⟨N47_2Fin.run_mem _ hrI, fun h0 => ?_⟩
    have := hs hrI ⟨zero_le_one, le_rfl⟩ (h0.trans hfin.symm)
    exact absurd he.2 (not_le.2 (this ▸ hr.2))
  rcases hx.eq_or_lt with h0 | h0
  · have hx0 : x = 0 := by cases s <;> simp only [Side.sign] at h0 <;> linarith
    have h1 : d.f (realPt x) = (Z s).run l := by
      rw [hx0, e1, ← hf.1.1.2.1]; simp [realPt]
    rw [h1]; exact key l ⟨le_rfl, hle⟩
  · have h1 : d.f (realPt x) ∈ (Z.across C s).openTrace := by rw [← hf.2 s]; exact ⟨_, ⟨x, h0, rfl⟩, rfl⟩
    rw [e3] at h1
    obtain ⟨r, hr, e⟩ := h1
    rw [← e]; exact key r (Ioo_subset_Ico_self hr)

/-- **Each cell has a code** with the same chart and lifts, and a given word. -/
theorem code_ex_gen {q : ℂ} (hs' : ∀ s, (Z s).Simple) (hend : ∀ s, (Z s).run 1 = pole) (hrim' : Disjoint C.U Z.rim) (hU : C.U ⊆ half)
    (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hn' : ∃ z ∈ H, ‖z‖ = 1 ∧ d.f (pt z) = pt q)
    (T2 : PairLift (closure H) (localCoord d.f) d.turn) (v : Word) :
    ∃ c, ChtRel (Z .left) (Z .right) (sInf {i | pt (planeList i) ∈ C.U}) c ∧ (∃ z ∈ H, ‖z‖ = 1 ∧ c.f z = q) ∧ c.cham = C ∧
      (∀ z ∈ H, c.ar z = d.arg z) ∧ c.v = v := by
  obtain ⟨y, hy, hy1, ey⟩ := hn'
  have hUi : C.U = d.f '' half := (N38_1Fin.frontier_strip hf.1).2.2
  have mU : ∀ z ∈ H, d.f (pt z) ∈ C.U := fun z hz => hUi ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hp : ∀ z ∈ closure H, d.f (pt z) ≠ pole := fun z hz => by
    rcases (cl_iff.1 hz).eq_or_lt with h0 | h0
    · have e : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by simpa using h0.symm))
      rw [e]
      rcases le_total 0 z.re with h1 | h1
      · exact (wall_ex hs' hend hC hf .right (by simpa [Side.sign] using h1)).2
      · exact (wall_ex hs' hend hC hf .left (by simpa [Side.sign] using h1)).2
    · exact fun e => N17_2Comp.pole_not_mem_half (e ▸ hU (mU z h0))
  have he : ∀ z ∈ closure H, d.f (pt z) = pt (localCoord d.f z) := fun z hz => (N57_2Fin.pt_value (hp z hz)).symm
  have hcs : ContinuousOn d.f (closure half) := hf.1.1.1.2
  have hcf : ContinuousOn (localCoord d.f) (closure H) := by
    have h1 : ContinuousOn (fun z => pt (localCoord d.f z)) (closure H) :=
      (hcs.comp OnePoint.continuous_coe.continuousOn fun z hz => pt_cl hz).congr fun z hz => (he z hz).symm
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.continuousOn_iff.2 h1
  have hdi : DifferentiableOn ℂ (localCoord d.f) H := (N17_2Chart.conformal (fun hp => N17_2Comp.pole_not_mem_half (hU hp)) hf.1).1
  have hin : InjOn (localCoord d.f) (closure H) := fun z hz x hx e =>
    OnePoint.coe_injective (hf.1.2 (pt_cl hz) (pt_cl hx) ((he z hz).trans ((congrArg pt e).trans (he x hx).symm)))
  have hA := N57_2Fin.turn_arg hdi (hin.mono subset_closure) (N27_3Fin.pairLift_mono T2 subset_closure)
  let c₁ : C(Cp, Sph) := ⟨fun q => d.f q.1, continuousOn_iff_continuous_domRestrict.1 hcs⟩
  let c₂ : C(Ch, ℂ) := ⟨fun q => localCoord d.f q.1, continuousOn_iff_continuous_domRestrict.1 hcf⟩
  let c₃ : C(Dm, ℝ) := ⟨fun q => d.turn q.1.1.1 q.1.2.1, T2.1.comp_continuous (f := fun q : Dm => ((q.1.1.1, q.1.2.1) : ℂ × ℂ)) (by fun_prop)
    fun q => ⟨q.1.1.2, q.1.2.2, fun e => q.2 (Subtype.ext e)⟩⟩
  let c₄ : C(N29_8Plane.Hs, ℝ) := ⟨fun q => d.arg q.1, continuousOn_iff_continuous_domRestrict.1 hA.1.1⟩
  let c : Cod := ((c₁, c₂), (c₃, c₄), v, (0, (0, 0, 0, 0)))
  have kf : ∀ z ∈ closure H, c.f z = localCoord d.f z := fun z hz => c.f_mk hz
  have ks : ∀ q ∈ closure half, c.sp q = d.f q := fun q hq => c.sp_mk hq
  have kt : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → c.tn z w = d.turn z w := fun z hz w hw hzw => by
    rw [Cod.tn, dite_eq_left ⟨⟨hz, hw⟩, hzw⟩]; rfl
  have ka : ∀ z ∈ H, c.ar z = d.arg z := fun z hz => N29_8Plane.ext0_eq _ hz
  have hpoleC : pole ∈ closure half := N17_2Chart.pole_mem
  have h0C : pt 0 ∈ closure half := pt_cl (by simpa using real_cl 0)
  have hrim := disjoint_left.1 hrim'
  have hval : ∀ z ∈ closure H, c.sp (pt z) = pt (c.f z) := fun z hz => by rw [ks _ (pt_cl hz), kf z hz]; exact he z hz
  have hcU : pt '' (c.f '' H) = C.U := by
    rw [hUi, image_image, half, image_image]
    exact image_congr fun z hz => by rw [← hval z (subset_closure hz), ks _ (pt_cl (subset_closure hz))]
  have hmU : ∀ z ∈ H, pt (c.f z) ∈ C.U := fun z hz => hcU ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hup : ∀ z ∈ H, c.f z ∈ H := fun z hz => by
    obtain ⟨v, hv, e⟩ := hU (hmU z hz)
    exact OnePoint.coe_injective e ▸ hv
  have hwl : ∀ s : Side, ∀ x : ℝ, 0 ≤ s.sign * x → pt (c.f x) ∈ (Z s).trace := fun s x hx => by
    rw [← hval _ (real_cl x), ks _ (pt_cl (real_cl x))]; exact (wall_ex hs' hend hC hf s hx).1
  have e0 : d.f (pt 0) = C.leave := hf.1.1.2.1
  have e1 : d.f pole = C.enter := hf.1.1.2.2
  obtain ⟨_, ⟨y0, hy0, rfl⟩, ey0⟩ : ∃ p ∈ half, d.f p = pt (planeList (sInf {i | pt (planeList i) ∈ C.U})) := by
    have h1 := first_mem hf.1.1.1.1.2.1.1 hf.1.1.1.1.2.1.2.nonempty fun h => N17_2Comp.pole_not_mem_half (hU h)
    exact (Set.ext_iff.1 hUi _).1 h1
  refine ⟨c, ⟨hdi.congr fun z hz => kf z (subset_closure hz), hval, fun q hq r hr e => ?_, hup,
    fun z hz => ⟨fun h => hrim (hmU z hz) (Or.inl h), fun h => hrim (hmU z hz) (Or.inr h)⟩, ⟨y0, hy0, ?_⟩, fun i hi z hz e => ?_,
    fun x hx => hwl .right x (by simpa [Side.sign] using hx), fun x hx => hwl .left x (by simpa [Side.sign] using hx), ?_, ?_,
    fun z hz x hx hzx => ?_, fun z hz => ?_⟩, ⟨y, hy, hy1, ?_⟩, ?_, ka, rfl⟩
  · rw [ks q hq, ks r hr] at e; exact hf.1.2 hq hr e
  · exact OnePoint.coe_injective ((hval y0 (subset_closure hy0)).symm.trans ((ks _ (pt_cl (subset_closure hy0))).trans ey0))
  · exact absurd (Nat.sInf_le (s := {i | pt (planeList i) ∈ C.U}) (show pt (planeList i) ∈ C.U from e ▸ hmU z hz)) (not_le.2 hi)
  · rw [ks _ hpoleC, e1]; exact hC.1
  · rw [ks _ hpoleC, ks _ h0C, e0, e1]; exact ⟨hC.2.2.1 _, hC.2.2.1 _⟩
  · rw [kt z hz x hx hzx, kt x hx z hz hzx.symm, kf z hz, kf x hx]; exact T2.2 z hz x hx hzx
  · rw [ka z hz]
    have h1 : ∀ᶠ m : ℕ in atTop, z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) ∈ {z}ᶜ ∩ H :=
      (seq_punct z).eventually (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)))
    refine ((hA.2 z hz).comp (seq_punct z)).congr' ?_
    filter_upwards [h1] with m hm
    exact (kt z (subset_closure hz) _ (subset_closure hm.2) fun e => hm.1 e.symm).symm
  · exact OnePoint.coe_injective ((hval y (subset_closure hy)).symm.trans ((ks _ (pt_cl (subset_closure hy))).trans ey))
  · show (⟨pt '' (c.f '' H), c.sp pole, c.sp (pt 0)⟩ : Chamber) = C
    rw [hcU, ks _ hpoleC, ks _ h0C, e0, e1]

/-- **Each valid cell has a normalized code.** -/
theorem code_ex (hO : Z.ordered X) (hX : X.start = pole) (hU : C.U ⊆ half) (hC : C ∈ Z.disks) (hv : d.coverValid K w u Z C) :
    ∃ n c, ChtRel (Z .left) (Z .right) n c ∧ Nrm n c ∧ c.cham = C ∧ ∀ z ∈ H, c.ar z = d.arg z := by
  obtain ⟨hf, hn, ⟨T2, -, -⟩, -, -⟩ := hv
  obtain ⟨c, h1, h2, h3, h4, -⟩ := code_ex_gen (fun s => (hO.1 s).1) (fun s => (hO.1 s).2.2.trans hX) (N57_2Fin.disk_rim hO hC) hU hC hf hn T2 .bare
  exact ⟨_, c, h1, h2, h3, h4⟩

end IGBlueprint.Lib.N64_6Fin
