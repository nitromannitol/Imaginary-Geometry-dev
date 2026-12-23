import IGBlueprint.Lib.N53_1FinERch

/-!
# Node 53.1: step `EraseStep`

`era_collapse`: for two paths through the same cells, the second along the projections of the curves of the first, the physical path of the first is erased to
the one of the second. `era_ae`: almost surely the interpolation and the strip path are such a pair. `eraseStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (Prj projects_iff)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (JJ pair_ae endStep)
open IGBlueprint.Lib.N29_5Fin (lt Icc_cases)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

variable {K : ℝ} {G : HGraph} {p : Seed} {d : Walls} {T : Set Lens} {B B' : Lens → Curve} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ}
  {F : ℝ → Sph} {χ : ℝ → ℝ}

/-- The past in another clock. -/
theorem part_clock (h : Clocked F χ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ((Curve.ofFun F).part 0 (χ u)).trace = F '' Icc 0 u := by
  rw [N15_1.trace_part _ le_rfl (h.maps hu).1 (h.maps hu).2]
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨v, hv, rfl⟩ := h.surj (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1, ht.2.trans (h.maps hu).2⟩)
    rcases le_total v u with h1 | h1
    · exact ⟨v, ⟨hv.1, h1⟩, (h.run v hv).symm⟩
    · rw [le_antisymm ht.2 (h.mono hu hv h1)]
      exact ⟨u, ⟨hu.1, le_rfl⟩, (h.run u hu).symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hv.1, hv.2.trans hu.2⟩
    exact ⟨χ v, ⟨(h.maps hvI).1, h.mono hvI hu hv.2⟩, h.run v hvI⟩

/-- The component of zero after the time `u`. -/
def aft (S : ℝ → ℂ) (u : ℝ) : Set Sph := activeRegion univ (pt 0) (estp S '' Icc 0 u)

theorem aft_one (S : ℝ → ℂ) : aft S 1 = ∅ := by
  unfold aft activeRegion; rw [ite_eq_left ⟨1, ⟨zero_le_one, le_rfl⟩, estp_one S⟩]

theorem aft_mid {a c : Passage} (R : Run a c T B φ S) (x : ℝ) : aft S (Real.sigmoid x) = Zc (Phy S x) := by
  unfold aft; rw [← phy_eq, active_zero (phy_closed R x) (zero_off S x)]

theorem aft_zero (S : ℝ → ℂ) : aft S 0 = Zc {pole} := by
  have h : estp S '' Icc 0 0 = {pole} := by rw [Icc_self, image_singleton, estp_zero]
  have h0 : pt 0 ∉ ({pole} : Set Sph) := fun h => OnePoint.coe_ne_infty _ h
  unfold aft; rw [h]; exact active_zero isClosed_singleton h0

/-- The clock of the erasure on the unit interval. -/
def ckI (T : Set Lens) (φ ψ q : Lens → ℝ → ℝ) (u : ℝ) : ℝ := if u ≤ 0 then 0 else if u < 1 then Real.sigmoid (ck T φ ψ q (lt u)) else 1

theorem ckI_zero : ckI T φ ψ q 0 = 0 := by simp [ckI]
theorem ckI_one : ckI T φ ψ q 1 = 1 := by simp [ckI]
theorem ckI_sig (x : ℝ) : ckI T φ ψ q (Real.sigmoid x) = Real.sigmoid (ck T φ ψ q x) := by
  have := sig_mem x
  simp [ckI, not_le.2 this.1, this.2, lt_sig]

theorem cases_sig {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : u = 0 ∨ u = 1 ∨ ∃ x, u = Real.sigmoid x := by
  rcases Icc_cases hu with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨lt u, (sig_lt h).symm⟩)

namespace Era

variable (H : Era p d T B B' φ ψ S S' q)
include H

omit H in
theorem ckI_maps {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ckI T φ ψ q u ∈ Icc (0:ℝ) 1 := by
  rcases cases_sig hu with rfl | rfl | ⟨x, rfl⟩
  · rw [ckI_zero]; exact i0
  · rw [ckI_one]; exact i1
  · rw [ckI_sig]; exact Ioo_subset_Icc_self (sig_mem _)

theorem ckI_mono {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u ≤ v) : ckI T φ ψ q u ≤ ckI T φ ψ q v := by
  rcases cases_sig hu with rfl | rfl | ⟨x, rfl⟩
  · rw [ckI_zero]; exact (ckI_maps hv).1
  · rw [le_antisymm hv.2 h]
  · rcases cases_sig hv with rfl | rfl | ⟨y, rfl⟩
    · exact absurd h (not_le.2 (sig_mem x).1)
    · rw [ckI_one]; exact (ckI_maps hu).2
    · rw [ckI_sig, ckI_sig]
      exact Real.sigmoid_le_iff.2 (H.toTwo.ck_mono (Real.sigmoid_le_iff.1 h))

theorem ckI_surj {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : ∃ u ∈ Icc (0:ℝ) 1, ckI T φ ψ q u = v := by
  rcases cases_sig hv with rfl | rfl | ⟨y, rfl⟩
  · exact ⟨0, i0, ckI_zero⟩
  · exact ⟨1, i1, ckI_one⟩
  · obtain ⟨x, rfl⟩ := H.toTwo.ck_surj y
    exact ⟨_, Ioo_subset_Icc_self (sig_mem x), ckI_sig x⟩

/-- **The components of zero of the two paths are the same.** -/
theorem aft_eq {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : aft S u = aft S' (ckI T φ ψ q u) := by
  rcases cases_sig hu with rfl | rfl | ⟨x, rfl⟩
  · rw [ckI_zero, aft_zero, aft_zero]
  · rw [ckI_one, aft_one, aft_one]
  · rw [ckI_sig, aft_mid H.one, aft_mid H.two]; exact H.zc_eq x

/-- **The components of the second path are different at different times.** -/
theorem aft_ne {u v : ℝ} (hu : 0 ≤ u) (h : u < v) (hv : v ≤ 1) : aft S' u ≠ aft S' v := by
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu, h.le.trans hv⟩
  have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hu.trans h.le, hv⟩
  have ne : ∀ {C : Set Sph}, pt 0 ∉ C → Zc C ≠ ∅ := fun {C} h0 e =>
    (e ▸ mem_connectedComponentIn (F := Cᶜ) h0 : pt 0 ∈ (∅ : Set Sph))
  have h0 : pt 0 ∉ ({pole} : Set Sph) := fun h => OnePoint.coe_ne_infty _ h
  rcases cases_sig hvI with rfl | rfl | ⟨y, rfl⟩
  · exact absurd h (not_lt.2 hu)
  · rw [aft_one]
    rcases cases_sig huI with rfl | rfl | ⟨x, rfl⟩
    · rw [aft_zero]; exact ne h0
    · exact absurd h (lt_irrefl _)
    · rw [aft_mid H.two]; exact ne (zero_off S' x)
  · rw [aft_mid H.two]
    rcases cases_sig huI with rfl | rfl | ⟨x, rfl⟩
    · rw [aft_zero]
      intro e
      refine H.zc_strict (show y - 1 < y by linarith) (Subset.antisymm ?_ ?_)
      · rw [← e]; exact zc_anti (singleton_subset_iff.2 (.inl rfl)) (zero_off S' _)
      · exact zc_anti (insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith)))) (zero_off S' y)
    · exact absurd h (not_lt.2 hv)
    · rw [aft_mid H.two]; exact H.zc_strict (Real.sigmoid_lt_iff.1 h)

/-- **The first path is erased to the second.** -/
theorem collapse (hT : ∀ l ∈ T, Thick (B l)) :
    ∃ θ, (Curve.ofFun (estp S)).collapse univ (pt 0) (Curve.ofFun (estp S')) θ := by
  obtain ⟨χ, hχ⟩ := exists_clocked (estp_cont H.one.cS H.one.top H.one.bot)
  obtain ⟨χ', hχ'⟩ := exists_clocked (estp_cont H.two.cS H.two.top H.two.bot)
  -- the clock of the first path is strict
  have hs : StrictMonoOn χ (Icc 0 1) := hχ.strict fun a b ha hab hb => by
    obtain ⟨a', a1, a2⟩ := exists_between hab
    obtain ⟨b', b1, b2⟩ := exists_between a2
    have ha' : a' ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt a1, a2.trans_le hb⟩
    have hb' : b' ∈ Ioo (0:ℝ) 1 := ⟨ha'.1.trans b1, b2.trans_le hb⟩
    obtain ⟨O, o1, ⟨w, hw⟩, o3⟩ := run_fat H.one H.inj H.full hT
      (show lt a' < lt b' from Real.sigmoid_lt_iff.1 (by rwa [sig_lt ha', sig_lt hb']))
    by_contra hn
    push Not at hn
    have key : ∀ y ∈ O, pt y = estp S a := fun y hy => by
      obtain ⟨t, ht, rfl⟩ := o3 hy
      have t1 : a' < Real.sigmoid t := by rw [← sig_lt ha']; exact Real.sigmoid_lt ht.1
      have t2 : Real.sigmoid t < b' := by rw [← sig_lt hb']; exact Real.sigmoid_lt ht.2
      rw [← hn _ ⟨(a1.trans t1).le, (t2.trans b2).le⟩, estp_sig]; rfl
    have h1 : O ⊆ {w} := fun y hy => OnePoint.coe_injective ((key y hy).trans (key w hw).symm)
    have h2 : O = {w} := h1.antisymm (singleton_subset_iff.2 hw)
    exact not_isOpen_singleton w (h2 ▸ o1)
  -- the change of clock
  choose! σ σ1 σ2 using fun t (ht : t ∈ Icc (0:ℝ) 1) => hχ.surj ht
  let θ : ℝ → ℝ := fun t => χ' (ckI T φ ψ q (σ t))
  have hθ : ∀ u ∈ Icc (0:ℝ) 1, θ (χ u) = χ' (ckI T φ ψ q u) := fun u hu => by
    show χ' (ckI T φ ψ q (σ (χ u))) = _
    rw [hs.injOn (σ1 _ (hχ.maps hu)) hu (σ2 _ (hχ.maps hu))]
  have mθ : MonotoneOn θ (Icc 0 1) := by
    intro s hs' t ht hst
    have h1 : σ s ≤ σ t := (hs.le_iff_le (σ1 s hs') (σ1 t ht)).1 (by rw [σ2 s hs', σ2 t ht]; exact hst)
    exact hχ'.mono (ckI_maps (σ1 s hs')) (ckI_maps (σ1 t ht)) (H.ckI_mono (σ1 s hs') (σ1 t ht) h1)
  have iθ : θ '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩; exact hχ'.maps (ckI_maps (σ1 t ht))
    · obtain ⟨w, hw, rfl⟩ := hχ'.surj hv
      obtain ⟨u, hu, rfl⟩ := H.ckI_surj hw
      exact ⟨χ u, hχ.maps hu, hθ u hu⟩
  have cθ : ContinuousOn θ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ t ∈ Icc (0:ℝ) 1, θ t ∈ Icc (0:ℝ) 1 := fun t ht => iθ ▸ mem_image_of_mem θ ht
    let g : unitInterval → unitInterval := fun t => ⟨θ t, hm t t.2⟩
    have hg : Monotone g := fun s t h => mθ s.2 t.2 h
    have hg' : Function.Surjective g := fun v => by
      obtain ⟨t, ht, e⟩ := (iθ.symm ▸ v.2 : (v:ℝ) ∈ θ '' Icc 0 1)
      exact ⟨⟨t, ht⟩, Subtype.ext e⟩
    exact continuous_subtype_val.comp (hg.continuous_of_surjective hg')
  -- the survivors
  have s1 : ∀ u ∈ Icc (0:ℝ) 1, (Curve.ofFun (estp S)).survivor univ (pt 0) (χ u) = aft S u := fun u hu => by
    unfold Curve.survivor; rw [part_clock hχ hu]; rfl
  have s2 : ∀ u ∈ Icc (0:ℝ) 1, (Curve.ofFun (estp S')).survivor univ (pt 0) (χ' u) = aft S' u := fun u hu => by
    unfold Curve.survivor; rw [part_clock hχ' hu]; rfl
  have fin : ∀ {F : ℝ → Sph} {χ : ℝ → ℝ}, Clocked F χ → (Curve.ofFun F).finish = F 1 := fun {F χ} h => by
    show (Curve.ofFun F).run 1 = _
    have h1 := h.run 1 i1
    rwa [h.toClk.one] at h1
  refine ⟨θ, ⟨cθ, mθ, iθ⟩, (fin hχ).trans (estp_one S), (fin hχ').trans (estp_one S'), fun s hsI => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hχ.surj hsI
  rw [hθ u hu, s1 u hu, s2 _ (ckI_maps hu)]
  refine ⟨H.aft_eq hu, fun hf => ?_, fun t ht => ?_⟩
  · rw [hχ.run u hu, hχ'.run _ (ckI_maps hu)]
    rcases cases_sig hu with rfl | rfl | ⟨x, rfl⟩
    · rw [ckI_zero, estp_zero, estp_zero]
    · rw [ckI_one, estp_one, estp_one]
    · rw [ckI_sig, estp_sig, estp_sig]
      have hrun : ∀ l ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, s < r → r < u → q l s ≠ q l u) →
          (B l).run r = (B' l).run (q l r) := fun l hl r hr h => (H.prj l hl).run r hr h
      have h1 := H.toTwo.ck_run hrun (x := x) fun a b ha hb e => hf ?_
      · unfold phy; rw [h1]
      · have sI' : ∀ x : ℝ, Real.sigmoid x ∈ Icc (0:ℝ) 1 := fun x => Ioo_subset_Icc_self (sig_mem x)
        refine ⟨_, hχ.maps (sI' a), _, hχ.maps (sI' b), hs (sI' a) hu (Real.sigmoid_lt ha), hs hu (sI' b) (Real.sigmoid_lt hb), ?_⟩
        rw [hθ _ (sI' a), hθ _ (sI' b), ckI_sig, ckI_sig, e]
  · obtain ⟨v, hv, rfl⟩ := hχ.surj ht
    rw [hθ v hv, s1 v hv, H.aft_eq hu, H.aft_eq hv]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← s2 _ (ckI_maps hu), ← s2 _ (ckI_maps hv), e]
    · congr 1
      rcases lt_trichotomy (ckI T φ ψ q u) (ckI T φ ψ q v) with h | h | h
      · exact absurd e (H.aft_ne (ckI_maps hu).1 h (ckI_maps hv).2)
      · exact h
      · exact absurd e.symm (H.aft_ne (ckI_maps hv).1 h (ckI_maps hu).2)

end Era

/-- **The projection in a cell.** -/
theorem prj_pair (H : Inp K G) : ∀ᵐ g ∂JJ K, ∃ Q, Prj (pairG K G g) (graphPath K (criticalPair K) g) pole 1 Q := by
  obtain ⟨hK, hG, hC⟩ := H
  filter_upwards [pair_ae hK hG, endStep K G hK hG, hC.1] with g a1 a2 a3
  have hx : pole ∈ (pairG K G g).trace := by rw [a1.2.2.1]; exact N1_1.pole_mem_closure_half
  have h0 : pole ≠ (pairG K G g).start := by rw [a1.1]; exact OnePoint.infty_ne_coe _
  obtain ⟨Q, hQ⟩ := (projects_iff hx h0).1 a3.1
  rw [N36_2Fin.first_eq a2] at hQ
  exact ⟨Q, hQ⟩

/-- **Step `EraseStep`.** -/
theorem eraseStep : EraseStep := by
  intro K G p H hp
  have h0 : ∀ {Ψ : HField → Prop}, (∀ᵐ g ∂JJ K, Ψ g) → ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled →
      Ψ (l.signedGap p x.rep) := fun {Ψ} hΨ => by
    filter_upwards [cells_ae H.narrow hp hΨ] with x a l hl hs
    have h2 := a 0 l (by rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]) hs
    rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h2
  filter_upwards [fil_ae H hp, h0 (prj_pair H), h0 (pair_ae H.narrow H.fill), thick_cells H hp] with x a1 a2 a3 a4
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  have hF' : N48_6Fin.Fam (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p x.rep)).2 T (crd K p x.rep) :=
    ⟨hF.str, hF.inc, hF.all, hF.one, hF.cpt, fun l hl => a1.chd l (hT l hl).1 (hT l hl).2⟩
  obtain ⟨ψ, S', R'⟩ := N48_6Fin.pathStep _ _ _ _ hF'
  have hc : ∀ l : Lens, crd K p x.rep l = graphPath K (criticalPair K) (l.signedGap p x.rep) := fun l => by
    unfold crd Lens.signedGap; rw [hp.2.1]
  choose! q hq using fun l (hl : l ∈ T) => a2 l (hT l hl).1 (hT l hl).2
  have hE : Era p (sectorWalls p x.rep) T (cel K G p x.rep) (crd K p x.rep) φ ψ S S' q := by
    refine ⟨⟨R, R', fun l hl => (hq l hl).mono, fun l hl => (hq l hl).img⟩, a1.shape.2.2.2.1, fun l hl => ?_,
      fun l hl => (a3 l (hT l hl).1 (hT l hl).2).2.2.1, fun l hl => (a3 l (hT l hl).1 (hT l hl).2).2.2.2⟩
    rw [hc]; exact hq l hl
  obtain ⟨θ, hθ⟩ := hE.collapse fun l hl => a4 l (hT l hl).1 (hT l hl).2
  refine ⟨θ, ?_⟩
  have hL := lay_of a1 hT R
  have hG := N48_6Fin.stg_of a1.toSct hT R'
  rw [hL.eq0, hG.eq0, N48_6Fin.strip_exp R.cS R.top R.bot, N48_6Fin.strip_exp R'.cS R'.top R'.bot]
  exact hθ

end IGBlueprint.Lib.N53_1Fin
