import ContactRoot
import IGBlueprint.Lib.N44_2FinInt
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N46_1DiskGood
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N47_3FinCrv
/-! # Node 79.1: `ForceImage` (igx-s4)
The force mark of the grown cut `J` reads in `I` as the highest contact of line 1 with the far arc.
The boundary map of the strip of `J` preserves the order of the old edge: two horizontal paths of `J` cannot cross
(`chords_meet`). The one case where line 1 is at that contact at the growth time is excluded because the map of the
ring of `J` is not constant on a boundary arc (maximum modulus on a square). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace IGBlueprint.Root79Line2
open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-! ## Crossing chords of the closed right half plane -/

theorem chords_right' {C N : Set ℂ} (hC : IsCompact C) (hCc : IsPreconnected C) (hCH : ∀ z ∈ C, 0 ≤ z.re)
    (hN : IsCompact N) (hNc : IsPreconnected N) (hNH : ∀ z ∈ N, 0 ≤ z.re) {α β s e : ℝ}
    (hα : (α:ℂ)*Complex.I ∈ C) (hβ : (β:ℂ)*Complex.I ∈ C) (hs : (s:ℂ)*Complex.I ∈ N) (he : (e:ℂ)*Complex.I ∈ N)
    (h1 : α < s) (h2 : s < β) (h3 : e < α ∨ β < e) : ∃ z, z ∈ C ∧ z ∈ N := by
  set f : ℂ → ℂ := fun z => (z.im:ℂ) + (z.re:ℂ)*Complex.I with hf
  have fc : Continuous f := by fun_prop
  have fre : ∀ z, (f z).re = z.im := fun z => by simp [hf]
  have fim : ∀ z, (f z).im = z.re := fun z => by simp [hf]
  have ff : ∀ z, f (f z) = z := fun z => by
    apply Complex.ext <;> simp [fre, fim]
  have fI : ∀ x : ℝ, f ((x:ℂ)*Complex.I) = (x:ℂ) := fun x => by
    apply Complex.ext <;> simp [fre, fim]
  obtain ⟨z, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := IGBlueprint.Lib.N44_2Fin.chords_meet (C := f '' C) (N := f '' N)
    (α := α) (β := β) (s := s) (e := e) (hC.image fc) (hCc.image f fc.continuousOn)
    (by rintro _ ⟨z, hz, rfl⟩; rw [fim]; exact hCH z hz) (hN.image fc) (hNc.image f fc.continuousOn)
    (by rintro _ ⟨z, hz, rfl⟩; rw [fim]; exact hNH z hz) ⟨_, hα, fI α⟩ ⟨_, hβ, fI β⟩ ⟨_, hs, fI s⟩ ⟨_, he, fI e⟩
    h1 h2 h3
  have huv : u = v := by rw [← ff u, ← ff v, hu', hv']
  exact ⟨u, hu, huv ▸ hv⟩

/-! ## Horizontal paths of a strip under a map which preserves the old edge -/

section Paths
variable {m M : ℝ} {Φc : ℂ → ℂ} (hm : 0 < m) (hc : ContinuousOn Φc {w | w.re ∈ Icc 0 m})
  (hre : ∀ w : ℂ, w.re ∈ Icc 0 m → 0 ≤ (Φc w).re) (hM : ∀ w : ℂ, w.re ∈ Icc 0 m → |(Φc w).im - w.im| ≤ M)
include hm hc hre hM

/-- From the boundary point `y` along the horizontal to the middle of the strip, along the middle line up (`σ = 1`)
or down (`σ = -1`), and back to the old edge far away. -/
theorem access (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (y B : ℝ) : ∃ (N : Set ℂ) (Y : ℝ), IsCompact N ∧ IsPreconnected N ∧
    (∀ z ∈ N, 0 ≤ z.re) ∧ Φc ((y:ℂ)*Complex.I) ∈ N ∧ (Y:ℂ)*Complex.I ∈ N ∧ B < σ*Y ∧
    ∀ z ∈ N, z = Φc ((y:ℂ)*Complex.I) ∨
      (∃ w : ℂ, w.re ∈ Ioo 0 m ∧ 0 ≤ σ*(w.im - y) ∧ z = Φc w) ∨ B < σ*z.im := by
  have hσ2 : σ*σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  set H : ℝ := |B| + |y| + |M| + 1 with hH
  have hH0 : 0 ≤ H := by positivity
  set ρ : ℝ → ℂ := fun x => (x:ℂ) + (y:ℂ)*Complex.I with hρ
  set lv : ℝ → ℂ := fun t => ((m/2 : ℝ) : ℂ) + ((y + σ*t : ℝ) : ℂ)*Complex.I with hlv
  have ρc : Continuous ρ := by fun_prop
  have lc : Continuous lv := by fun_prop
  have ρre : ∀ x, (ρ x).re = x := fun x => by simp [hρ]
  have ρim : ∀ x, (ρ x).im = y := fun x => by simp [hρ]
  have lre : ∀ t, (lv t).re = m/2 := fun t => by simp [hlv]
  have lim : ∀ t, (lv t).im = y + σ*t := fun t => by simp [hlv]
  have ρS : MapsTo ρ (Icc 0 (m/2)) {w | w.re ∈ Icc 0 m} := fun x hx => by
    show (ρ x).re ∈ Icc 0 m
    rw [ρre]; exact ⟨hx.1, by linarith [hx.2]⟩
  have lS : ∀ t, (lv t).re ∈ Icc 0 m := fun t => by rw [lre]; constructor <;> linarith
  set e : ℂ := Φc (lv H) with he
  have hY : B < σ*e.im := by
    have h1 := abs_le.1 (hM _ (lS H))
    rw [lim, ← he] at h1
    have h2 : |σ*(e.im - (y+σ*H))| ≤ |M| := by
      rw [abs_mul, hσa, one_mul]
      exact (abs_le.2 h1).trans (le_abs_self M)
    have h3 := (abs_le.1 h2).1
    have h4 : σ*(e.im - (y+σ*H)) = σ*e.im - σ*y - H := by
      linear_combination -H*hσ2
    have h5 : -|y| ≤ σ*y := by
      have := neg_abs_le (σ*y)
      rwa [abs_mul, hσa, one_mul] at this
    linarith [le_abs_self B]
  set hz : ℝ → ℂ := fun x => (x:ℂ) + (e.im:ℂ)*Complex.I with hhz
  have zc : Continuous hz := by fun_prop
  have zre : ∀ x, (hz x).re = x := fun x => by simp [hhz]
  have zim : ∀ x, (hz x).im = e.im := fun x => by simp [hhz]
  have he0 : 0 ≤ e.re := hre _ (lS H)
  have i1 : IsCompact ((Φc ∘ ρ) '' Icc 0 (m/2)) ∧ IsPreconnected ((Φc ∘ ρ) '' Icc 0 (m/2)) :=
    ⟨isCompact_Icc.image_of_continuousOn (hc.comp ρc.continuousOn ρS),
      isPreconnected_Icc.image _ (hc.comp ρc.continuousOn ρS)⟩
  have lcon : ContinuousOn (Φc ∘ lv) (Icc 0 H) := hc.comp lc.continuousOn fun t _ => lS t
  have i2 : IsCompact ((Φc ∘ lv) '' Icc 0 H) ∧ IsPreconnected ((Φc ∘ lv) '' Icc 0 H) :=
    ⟨isCompact_Icc.image_of_continuousOn lcon, isPreconnected_Icc.image _ lcon⟩
  have i3 : IsCompact (hz '' Icc 0 e.re) ∧ IsPreconnected (hz '' Icc 0 e.re) :=
    ⟨isCompact_Icc.image zc, isPreconnected_Icc.image _ zc.continuousOn⟩
  have eρ : ρ 0 = (y:ℂ)*Complex.I := by simp [hρ]
  have j1 : ρ (m/2) = lv 0 := by simp [hρ, hlv]
  have j2 : hz e.re = e := by
    apply Complex.ext
    · rw [zre]
    · rw [zim]
  refine ⟨(Φc ∘ ρ) '' Icc 0 (m/2) ∪ (Φc ∘ lv) '' Icc 0 H ∪ hz '' Icc 0 e.re, e.im,
    (i1.1.union i2.1).union i3.1, ?_, ?_, ?_, ?_, hY, ?_⟩
  · refine IsPreconnected.union e ?_ ?_ (IsPreconnected.union (Φc (lv 0)) ?_ ?_ i1.2 i2.2) i3.2
    · exact Or.inr ⟨H, ⟨hH0, le_rfl⟩, rfl⟩
    · exact ⟨e.re, ⟨he0, le_rfl⟩, j2⟩
    · exact ⟨m/2, ⟨by linarith, le_rfl⟩, by simp [j1]⟩
    · exact ⟨0, ⟨le_rfl, hH0⟩, rfl⟩
  · rintro z ((⟨x, hx, rfl⟩ | ⟨t, _, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact hre _ (ρS hx)
    · exact hre _ (lS t)
    · rw [zre]; exact hx.1
  · exact Or.inl (Or.inl ⟨0, ⟨le_rfl, by linarith⟩, by simp [eρ]⟩)
  · refine Or.inr ⟨0, ⟨le_rfl, he0⟩, ?_⟩
    simp [hhz]
  · rintro z ((⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨x, hx, rfl⟩)
    · rcases hx.1.lt_or_eq with h | h
      · refine Or.inr (Or.inl ⟨ρ x, ?_, ?_, rfl⟩)
        · rw [ρre]; exact ⟨h, by linarith [hx.2]⟩
        · rw [ρim]; simp
      · exact Or.inl (by rw [← h]; simp [eρ])
    · refine Or.inr (Or.inl ⟨lv t, ?_, ?_, rfl⟩)
      · rw [lre]; constructor <;> linarith
      · rw [lim, show σ*(y + σ*t - y) = t by linear_combination t*hσ2]
        exact ht.1
    · exact Or.inr (Or.inr (by rw [zim]; exact hY))

omit hm hc hre in
/-- The path downward from `y0` and the path upward from `y1 > y0` do not meet. -/
theorem paths_apart (hinj : InjOn Φc {w | w.re ∈ Ioo 0 m}) {y0 y1 B : ℝ} (h01 : y0 < y1)
    (hB : |y0| + |y1| + |M| + 1 ≤ B)
    (hb0 : ∀ w : ℂ, w.re ∈ Ioo 0 m → Φc w ≠ Φc ((y0:ℂ)*Complex.I))
    (hb1 : ∀ w : ℂ, w.re ∈ Ioo 0 m → Φc w ≠ Φc ((y1:ℂ)*Complex.I))
    (hne : Φc ((y0:ℂ)*Complex.I) ≠ Φc ((y1:ℂ)*Complex.I))
    (hm0 : (0:ℝ) ∈ Icc 0 m) {z : ℂ}
    (h0 : z = Φc ((y0:ℂ)*Complex.I) ∨ (∃ w : ℂ, w.re ∈ Ioo 0 m ∧ 0 ≤ (-1)*(w.im - y0) ∧ z = Φc w) ∨ B < (-1)*z.im)
    (h1 : z = Φc ((y1:ℂ)*Complex.I) ∨ (∃ w : ℂ, w.re ∈ Ioo 0 m ∧ 0 ≤ 1*(w.im - y1) ∧ z = Φc w) ∨ B < 1*z.im) :
    False := by
  have hbd : ∀ y : ℝ, |(Φc ((y:ℂ)*Complex.I)).im - y| ≤ |M| := fun y => by
    have := hM ((y:ℂ)*Complex.I) (by simpa using hm0)
    simpa using this.trans (le_abs_self M)
  have hin : ∀ w : ℂ, w.re ∈ Ioo 0 m → |(Φc w).im - w.im| ≤ |M| := fun w hw =>
    (hM w ⟨hw.1.le, hw.2.le⟩).trans (le_abs_self M)
  have a0 := le_abs_self y0
  have a0' := neg_abs_le y0
  have a1 := le_abs_self y1
  have a1' := neg_abs_le y1
  have aM := abs_nonneg M
  rcases h0 with e0 | ⟨w, hw, hwy, e0⟩ | e0 <;> rcases h1 with e1 | ⟨w', hw', hwy', e1⟩ | e1
  · exact hne (e0.symm.trans e1)
  · exact hb0 w' hw' (e1.symm.trans e0)
  · have := (abs_le.1 (hbd y0)).2
    rw [← e0] at this; linarith [abs_nonneg y1]
  · exact hb1 w hw (e0.symm.trans e1)
  · have := hinj hw hw' (e0.symm.trans e1)
    subst this
    linarith
  · have := (abs_le.1 (hin w hw)).2
    rw [← e0] at this; linarith [abs_nonneg y1]
  · have := (abs_le.1 (hbd y1)).1
    rw [← e1] at this; linarith [abs_nonneg y0]
  · have := (abs_le.1 (hin w' hw')).1
    rw [← e1] at this; linarith [abs_nonneg y0]
  · linarith [abs_nonneg y0, abs_nonneg y1]

/-- **The boundary map preserves the order of the old edge.** -/
theorem edge_order (hinj : InjOn Φc {w | w.re ∈ Ioo 0 m}) (hpos : ∀ w : ℂ, w.re ∈ Ioo 0 m → 0 < (Φc w).re)
    {y0 y1 P Q : ℝ} (h01 : y0 < y1) (h0 : Φc ((y0:ℂ)*Complex.I) = (P:ℂ)*Complex.I)
    (h1 : Φc ((y1:ℂ)*Complex.I) = (Q:ℂ)*Complex.I) : P ≤ Q := by
  by_contra hPQ
  rw [not_le] at hPQ
  set B : ℝ := |y0| + |y1| + |M| + |P| + |Q| + 1 with hB
  obtain ⟨D, L, Dc, Dp, Dre, Db, DL, hL, Dch⟩ := access hm hc hre hM (-1) (Or.inr rfl) y0 B
  obtain ⟨U, H, Uc, Up, Ure, Ub, UH, hH, Uch⟩ := access hm hc hre hM 1 (Or.inl rfl) y1 B
  have hbI : ∀ (w : ℂ), w.re ∈ Ioo 0 m → ∀ x : ℝ, Φc w ≠ (x:ℂ)*Complex.I := fun w hw x e => by
    have := hpos w hw
    rw [e] at this
    simp at this
  have aP := neg_abs_le P
  have aP' := le_abs_self P
  have aQ := neg_abs_le Q
  have aQ' := le_abs_self Q
  have := abs_nonneg y0
  have := abs_nonneg y1
  have := abs_nonneg M
  rw [h0] at Db
  rw [h1] at Ub
  obtain ⟨z, hzD, hzU⟩ := chords_right' Dc Dp Dre Uc Up Ure (α := L) (β := P) (s := Q) (e := H) DL Db Ub UH
    (by linarith [abs_nonneg P, abs_nonneg Q]) hPQ (Or.inr (by linarith [abs_nonneg Q]))
  refine paths_apart hM hinj h01 (B := B) (by linarith [abs_nonneg P, abs_nonneg Q])
    (fun w hw => h0 ▸ hbI w hw P) (fun w hw => h1 ▸ hbI w hw Q) ?_ ⟨le_rfl, hm.le⟩ (Dch z hzD) (Uch z hzU)
  rw [h0, h1]
  intro e
  exact hPQ.ne' (pt_mul_I_inj (congrArg pt e))

end Paths

/-! ## The map of a ring -/

theorem exp_in_ring {I : AnnularCut} {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus:ℂ)) ∈ ring I.modulus := by
  have h : (w - (I.modulus:ℂ)).re = w.re - I.modulus := by simp
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_exp, h, Real.exp_lt_exp]; linarith [hw.1]
  · rw [Complex.norm_exp, h, Real.exp_lt_one_iff]; linarith [hw.2]

theorem strip_closure {I : AnnularCut} (hm : 0 < I.modulus) : closure I.openStrip = closedStrip I.modulus := by
  have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]
  rfl

theorem logPoint_cont {I : AnnularCut} (hI : I.marked) : ContinuousOn I.logPoint (closedStrip I.modulus) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set g : ℂ → Sph := fun w => pt (Complex.exp (w - (I.modulus:ℂ))) with hg
  have gc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have gm : MapsTo g (closedStrip I.modulus) (closure (pt '' ring I.modulus)) := by
    intro w hw
    have h1 : g '' I.openStrip ⊆ pt '' ring I.modulus := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, exp_in_ring hv, rfl⟩
    rw [← strip_closure hm] at hw
    exact closure_mono h1 (image_closure_subset_closure_image gc ⟨w, hw, rfl⟩)
  exact hI.2.2.2.2.1.2.comp gc.continuousOn gm

theorem logPoint_mem {I : AnnularCut} (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : I.logPoint w ∈ I.region :=
  hI.2.2.2.2.1.1.2.2.1.mapsTo ⟨_, exp_in_ring hw, rfl⟩

theorem logPoint_eq {I : AnnularCut} (hI : I.marked) {w w' : ℂ} (hw : w ∈ I.openStrip) (hw' : w' ∈ I.openStrip)
    (e : I.logPoint w = I.logPoint w') : ∃ n : ℤ, w = w' + (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  have h1 : pt (Complex.exp (w - (I.modulus:ℂ))) = pt (Complex.exp (w' - (I.modulus:ℂ))) :=
    hI.2.2.2.2.1.1.2.2.1.injOn ⟨_, exp_in_ring hw, rfl⟩ ⟨_, exp_in_ring hw', rfl⟩ e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
  exact ⟨n, by linear_combination hn⟩

theorem logPoint_shift (I : AnnularCut) (w : ℂ) (n : ℤ) :
    I.logPoint (w + (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) = I.logPoint w := by
  unfold AnnularCut.logPoint
  rw [show w + (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) - (I.modulus:ℂ)
      = (w - (I.modulus:ℂ)) + (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The map of the ring is not constant on an arc of the inner circle. -/
theorem not_const_edge {J : AnnularCut} (hJ : J.marked) (c : ℂ) {a b : ℝ} (hab : a < b)
    (h : ∀ y ∈ Ioo a b, J.logPoint ((y:ℂ)*Complex.I) = pt c) : False := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  -- the only point of the strip, up to periods, where the value is `pole`
  obtain ⟨d, hd, hpole⟩ : ∃ d > (0:ℝ), ∀ w : ℂ, w ∈ J.openStrip → w.re < d → J.logPoint w ≠ pole := by
    by_cases hp : ∃ w0 ∈ J.openStrip, J.logPoint w0 = pole
    swap
    · exact ⟨1, one_pos, fun w hw _ e => hp ⟨w, hw, e⟩⟩
    obtain ⟨w0, hw0, e0⟩ := hp
    refine ⟨w0.re, hw0.1, fun w hw hlt e => ?_⟩
    obtain ⟨n, hn⟩ := logPoint_eq hJ hw hw0 (e.trans e0.symm)
    have := congrArg Complex.re hn
    simp at this
    linarith
  set ρ : ℝ := min (min (J.modulus/4) (d/4)) (min ((b-a)/8) 1) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) one_pos)
  have ρ1 : ρ ≤ J.modulus/4 := (min_le_left _ _).trans (min_le_left _ _)
  have ρ2 : ρ ≤ d/4 := (min_le_left _ _).trans (min_le_right _ _)
  have ρ3 : ρ ≤ (b-a)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have ρ4 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set g : ℂ → ℂ := fun w => value (J.logPoint w) - c with hg
  have key : ∀ y1 : ℝ, a + 2*ρ < y1 → y1 < b - 2*ρ →
      J.logPoint ((ρ:ℂ) + (y1:ℂ)*Complex.I) = pt c := by
    intro y1 hy1 hy1'
    set p : ℂ := (ρ:ℂ) + (y1:ℂ)*Complex.I with hp
    have pre : p.re = ρ := by simp [hp]
    have pim : p.im = y1 := by simp [hp]
    set S : Set ℂ := {z | |(z - p).re| < ρ ∧ |(z - p).im| < ρ} with hS
    set S' : Set ℂ := {z | |(z - p).re| ≤ ρ ∧ |(z - p).im| ≤ ρ} with hS'
    have So : IsOpen S :=
      (isOpen_lt (f := fun z : ℂ => |(z - p).re|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun z : ℂ => |(z - p).im|) (by fun_prop) continuous_const)
    have S'c : IsClosed S' :=
      (isClosed_le (f := fun z : ℂ => |(z - p).re|) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun z : ℂ => |(z - p).im|) (by fun_prop) continuous_const)
    have SS' : S ⊆ S' := fun z hz => ⟨hz.1.le, hz.2.le⟩
    have hcl : closure S ⊆ S' := closure_minimal SS' S'c
    have hbdd : Bornology.IsBounded S := by
      refine (Metric.isBounded_closedBall (x := p) (r := 2*ρ)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hz.1.le, hz.2.le])
    -- the four quarter turns about `p`
    set R : ℂ → ℂ → ℂ := fun ω z => p + ω*(z - p) with hR
    have hrot : ∀ ω ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ), MapsTo (R ω) S' S' ∧ MapsTo (R ω) S S := by
      intro ω hω
      have e : ∀ z, R ω z - p = ω*(z - p) := fun z => by simp [hR]
      rcases hω with rfl | rfl | rfl | rfl
      all_goals
        constructor <;> intro z hz <;> refine ⟨?_, ?_⟩ <;> rw [e] <;>
          simp only [one_mul, neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im,
            abs_neg] <;> first | exact hz.1 | exact hz.2
    have hstrip : ∀ z ∈ S', z.re ∈ Icc 0 (2*ρ) ∧ z.im ∈ Ioo a b := by
      intro z hz
      have h1 := abs_le.1 hz.1
      have h2 := abs_le.1 hz.2
      rw [Complex.sub_re, pre] at h1
      rw [Complex.sub_im, pim] at h2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hcs : ∀ z ∈ S', z ∈ closedStrip J.modulus := fun z hz =>
      ⟨(hstrip z hz).1.1, (hstrip z hz).1.2.trans (by linarith)⟩
    have hleft : ∀ z ∈ S', z.re = 0 → J.logPoint z = pt c := by
      intro z hz h0
      have e : z = (z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [h0]
      rw [e]
      exact h _ (hstrip z hz).2
    have hfin : ∀ z ∈ S', J.logPoint z ≠ pole := by
      intro z hz
      rcases (hstrip z hz).1.1.lt_or_eq with h0 | h0
      · refine hpole z ⟨h0, ?_⟩ ?_
        · exact (hstrip z hz).1.2.trans_lt (by linarith)
        · exact (hstrip z hz).1.2.trans_lt (by linarith)
      · rw [hleft z hz h0.symm]
        exact OnePoint.coe_ne_infty c
    have gcont : ContinuousOn g S' := by
      refine ContinuousOn.sub (fun z hz => ?_) continuousOn_const
      have h1 : ContinuousWithinAt J.logPoint S' z := ((logPoint_cont hJ) z (hcs z hz)).mono hcs
      have h2 : ContinuousAt value (J.logPoint z) := by
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
        rw [← hv]
        exact IGBlueprint.Lib.N1_1.continuousAt_value v
      exact h2.comp_continuousWithinAt h1
    have gdiff : ∀ z ∈ S, DifferentiableAt ℂ g z := by
      intro z hz
      have hz' := SS' hz
      have h0 : 0 < z.re := by
        have h1 := (abs_lt.1 hz.1).1
        rw [Complex.sub_re, pre] at h1
        linarith
      have ho : z ∈ J.openStrip := ⟨h0, (hstrip z hz').1.2.trans_lt (by linarith)⟩
      have h1 : DifferentiableAt ℂ (localCoord J.map) (Complex.exp (z - (J.modulus:ℂ))) :=
        hJ.2.2.2.2.1.1.2.2.2.2 _ ⟨_, exp_in_ring ho, rfl⟩ (hfin z hz')
      have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w - (J.modulus:ℂ))) z := by fun_prop
      exact (DifferentiableAt.comp z (f := fun w : ℂ => Complex.exp (w - (J.modulus:ℂ))) h1 h2).sub_const c
    set F : ℂ → ℂ := fun z => g (R 1 z) * g (R Complex.I z) * g (R (-1) z) * g (R (-Complex.I) z) with hF
    have m1 : (1:ℂ) ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by simp
    have m2 : Complex.I ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by simp
    have m3 : (-1:ℂ) ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by simp
    have m4 : -Complex.I ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by simp
    have Fd : DifferentiableOn ℂ F S := by
      intro z hz
      have f : ∀ ω ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ), DifferentiableAt ℂ (fun z => g (R ω z)) z := by
        intro ω hω
        exact (gdiff _ ((hrot ω hω).2 hz)).comp z (by fun_prop)
      exact ((((f _ m1).mul (f _ m2)).mul (f _ m3)).mul (f _ m4)).differentiableWithinAt
    have Fc : ContinuousOn F S' := by
      have f : ∀ ω ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ), ContinuousOn (fun z => g (R ω z)) S' := by
        intro ω hω
        exact gcont.comp (Continuous.continuousOn (by fun_prop)) (hrot ω hω).1
      exact (((f _ m1).mul (f _ m2)).mul (f _ m3)).mul (f _ m4)
    have Ff : ∀ z ∈ frontier S, ‖F z‖ ≤ 0 := by
      intro z hz
      rw [So.frontier_eq] at hz
      have hz' := hcl hz.1
      have zero : ∀ ω ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ), (ω*(z - p)).re = -ρ → g (R ω z) = 0 := by
        intro ω hω e
        have h1 : (R ω z).re = 0 := by
          show (p + ω*(z - p)).re = 0
          rw [Complex.add_re, pre, e]; ring
        show value (J.logPoint (R ω z)) - c = 0
        rw [hleft _ ((hrot ω hω).1 hz') h1]
        exact sub_self c
      have hside : (z - p).re = -ρ ∨ (z - p).im = ρ ∨ (z - p).re = ρ ∨ (z - p).im = -ρ := by
        by_contra hn
        simp only [not_or] at hn
        have h1 := abs_le.1 hz'.1
        have h2 := abs_le.1 hz'.2
        refine hz.2 ⟨abs_lt.2 ⟨lt_of_le_of_ne h1.1 (Ne.symm hn.1), lt_of_le_of_ne h1.2 hn.2.2.1⟩,
          abs_lt.2 ⟨lt_of_le_of_ne h2.1 (Ne.symm hn.2.2.2), lt_of_le_of_ne h2.2 hn.2.1⟩⟩
      have F0 : F z = 0 := by
        show g (R 1 z) * g (R Complex.I z) * g (R (-1) z) * g (R (-Complex.I) z) = 0
        rcases hside with e | e | e | e
        · rw [zero 1 m1 (by rw [one_mul]; exact e)]; ring
        · rw [zero Complex.I m2 (by rw [Complex.I_mul_re, e])]; ring
        · rw [zero (-1) m3 (by rw [neg_one_mul, Complex.neg_re, e])]; ring
        · rw [zero (-Complex.I) m4 (by rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, e])]; ring
      rw [F0, norm_zero]
    have pS : p ∈ S := by
      constructor <;> simp [hρ0]
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd
      ⟨Fd, Fc.mono hcl⟩ Ff (subset_closure pS)
    have h2 : F p = g p ^ 4 := by
      have e : ∀ ω : ℂ, R ω p = p := fun ω => by simp [hR]
      show g (R 1 p) * g (R Complex.I p) * g (R (-1) p) * g (R (-Complex.I) p) = g p ^ 4
      rw [e, e, e, e]; ring
    rw [h2, norm_le_zero_iff] at h1
    have h3 : g p = 0 := eq_zero_of_pow_eq_zero h1
    have h4 : value (J.logPoint p) = c := sub_eq_zero.1 h3
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (hfin p (SS' pS))
    rw [← hv] at h4 ⊢
    exact congrArg pt h4
  have e1 := key (a + 3*ρ) (by linarith) (by linarith)
  have e2 := key (a + 4*ρ) (by linarith) (by linarith)
  have ho : ∀ y : ℝ, (ρ:ℂ) + (y:ℂ)*Complex.I ∈ J.openStrip := fun y => by
    refine ⟨?_, ?_⟩
    · simpa using hρ0
    · have : ρ < J.modulus := by linarith
      simpa using this
  obtain ⟨n, hn⟩ := logPoint_eq hJ (ho (a + 4*ρ)) (ho (a + 3*ρ)) (e2.trans e1.symm)
  have h1 := congrArg Complex.im hn
  simp at h1
  have hπ := Real.pi_gt_three
  rcases lt_trichotomy n 0 with h2 | h2 | h2
  · have : (n:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h2
    nlinarith
  · rw [h2] at h1
    simp at h1
    linarith
  · have : (1:ℝ) ≤ n := by exact_mod_cast h2
    nlinarith

/-! ## The theorem -/

/-- The equivariant conformal map of `J`'s strip into `I`'s strip is one to one. -/
theorem reads_inj {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {Φ Φc : ℂ → ℂ} (h : Closes I J Φ Φc)
    (hmaps : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip) : InjOn Φc {w | w.re ∈ Ioo 0 J.modulus} := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  set τ : ℂ := 2*(Real.pi:ℂ)*Complex.I with hτ
  have hτ0 : τ ≠ 0 := Complex.two_pi_I_ne_zero
  have oc : ∀ w ∈ J.openStrip, w ∈ closedStrip J.modulus := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hsh : ∀ w ∈ J.openStrip, ∀ k : ℤ, w + (k:ℂ)*τ ∈ J.openStrip := by
    intro w hw k
    show (w + (k:ℂ)*τ).re ∈ Ioo 0 J.modulus
    have : (w + (k:ℂ)*τ).re = w.re := by simp [hτ]
    rw [this]; exact hw
  have hin : ∀ w ∈ J.openStrip, Φc w ∈ I.openStrip := fun w hw => by rw [h.eq hw]; exact hmaps w hw
  have per : ∀ w ∈ J.openStrip, ∀ k : ℤ, Φc (w + (k:ℂ)*τ) = Φc w + (k:ℂ)*τ := by
    intro w0 hw0 k
    have hex : ∀ w ∈ J.openStrip, ∃ n : ℤ, Φc (w + (k:ℂ)*τ) = Φc w + (n:ℂ)*τ := by
      intro w hw
      refine logPoint_eq hI (hin _ (hsh w hw k)) (hin w hw) ?_
      rw [h.comm _ (oc _ (hsh w hw k)), h.comm _ (oc w hw), logPoint_shift]
    set d : ℂ → ℝ := fun w => ((Φc (w + (k:ℂ)*τ) - Φc w)/τ).re with hd
    have hdn : ∀ w ∈ J.openStrip, ∀ n : ℤ, Φc (w + (k:ℂ)*τ) = Φc w + (n:ℂ)*τ → d w = n := by
      intro w _ n e
      show ((Φc (w + (k:ℂ)*τ) - Φc w)/τ).re = n
      rw [e, add_sub_cancel_left, mul_div_cancel_right₀ _ hτ0]
      simp
    have cO : ContinuousOn Φc J.openStrip := h.cont.mono oc
    have dc : ContinuousOn d J.openStrip := by
      refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div_const (ContinuousOn.sub ?_ cO) τ)
      exact cO.comp (Continuous.continuousOn (by fun_prop)) fun w hw => hsh w hw k
    have conn : IsPreconnected J.openStrip := by
      have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [this]
      exact ((convex_Ioo 0 J.modulus).linear_preimage Complex.reLm).isPreconnected
    obtain ⟨n, hn⟩ := hex w0 hw0
    have all : ∀ w ∈ J.openStrip, Φc (w + (k:ℂ)*τ) = Φc w + (n:ℂ)*τ := by
      intro w hw
      obtain ⟨n', hn'⟩ := hex w hw
      have : n' = n := by
        by_contra hne
        have img := conn.image d dc
        have i1 : (n:ℝ) ∈ d '' J.openStrip := ⟨w0, hw0, hdn w0 hw0 n hn⟩
        have i2 : (n':ℝ) ∈ d '' J.openStrip := ⟨w, hw, hdn w hw n' hn'⟩
        have half : ∀ z : ℤ, (z:ℝ) + 1/2 ∈ d '' J.openStrip → False := by
          rintro z ⟨v, hv, ev⟩
          obtain ⟨j, hj⟩ := hex v hv
          rw [hdn v hv j hj] at ev
          have e2 : (2*j : ℤ) = 2*z+1 := by
            exact_mod_cast (show (2:ℝ)*j = 2*z+1 by linarith)
          omega
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine half n' (img.Icc_subset i2 i1 ⟨by linarith, ?_⟩)
          have : (n':ℝ) + 1 ≤ n := by exact_mod_cast hlt
          linarith
        · refine half n (img.Icc_subset i1 i2 ⟨by linarith, ?_⟩)
          have : (n:ℝ) + 1 ≤ n' := by exact_mod_cast hlt
          linarith
      rw [hn', this]
    have iter : ∀ j : ℕ, Φc (w0 + ((j*k : ℤ):ℂ)*τ) = Φc w0 + ((j*n : ℤ):ℂ)*τ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have e1 : w0 + (((j+1 : ℕ)*k : ℤ):ℂ)*τ = (w0 + ((j*k : ℤ):ℂ)*τ) + (k:ℂ)*τ := by push_cast; ring
        rw [e1, all _ (hsh w0 hw0 _), ih]; push_cast; ring
    obtain ⟨M, hM⟩ := h.near
    have imτ : ∀ z : ℤ, ((z:ℂ)*τ).im = (z:ℝ)*(2*Real.pi) := fun z => by simp [hτ]
    have hnk : n = k := by
      by_contra hne
      have h1 : (1:ℝ) ≤ |(n:ℝ) - k| := by
        have : (1:ℤ) ≤ |n - k| := Int.one_le_abs (sub_ne_zero.2 hne)
        exact_mod_cast this
      obtain ⟨j, hj⟩ := exists_nat_gt (|M| + |(Φc w0).im - w0.im|)
      have h2 := hM _ (oc _ (hsh w0 hw0 (j*k)))
      rw [iter j, Complex.add_im, Complex.add_im, imτ, imτ] at h2
      have h3 : |(j:ℝ)*(2*Real.pi)*((n:ℝ)-k)| ≤ |M| + |(Φc w0).im - w0.im| := by
        have e : (j:ℝ)*(2*Real.pi)*((n:ℝ)-k) = ((Φc w0).im + ((j*n : ℤ):ℝ)*(2*Real.pi)
            - (w0.im + ((j*k : ℤ):ℝ)*(2*Real.pi))) - ((Φc w0).im - w0.im) := by push_cast; ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add (h2.trans (le_abs_self M)) le_rfl)
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (j:ℝ)*(2*Real.pi) by positivity)] at h3
      have h4 : (j:ℝ) ≤ (j:ℝ)*(2*Real.pi)*|(n:ℝ)-k| := by
        have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have : (1:ℝ) ≤ 2*Real.pi*|(n:ℝ)-k| := by
          nlinarith [Real.pi_gt_three]
        nlinarith
      linarith
    rw [all w0 hw0, hnk]
  intro w hw w' hw' e
  have h1 : J.logPoint w = J.logPoint w' := by
    rw [← h.comm w (oc w hw), ← h.comm w' (oc w' hw'), e]
  obtain ⟨n, hn⟩ := logPoint_eq hJ hw hw' h1
  have h2 := per w' hw' n
  rw [← hn, e] at h2
  have h3 : (n:ℂ)*τ = 0 := by linear_combination -h2
  rw [hn, h3, add_zero]

theorem forceImage (p : PairParameters) : ForceImage p := by
  intro I J hI hJ hJs A T hAs hA0 hAt hct hG Φ hR Φc hcl hne hre
  have hIm : I.marked := hI.1
  have hsI : I.force - I.driver ∈ Ioo 0 fullTurn := hI.2.1
  have hsJ : J.force - J.driver ∈ Ioo 0 fullTurn := hJs
  obtain ⟨hTI, hstub, -⟩ := hG
  have hm : 0 < J.modulus := hJ.2.2.2.1
  obtain ⟨M, hM0⟩ := hcl.near
  have hdf : I.driver < I.force := by linarith [hsI.1]
  have hJdf : J.driver < J.force := by linarith [hsJ.1]
  -- the line in strip coordinates
  set a : ℝ → ℂ := fun u => value (A.run u) with ha
  have hrun : ∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (a u) ∧ 0 ≤ (a u).re ∧ (a u).re < I.modulus := by
    intro u hu
    have h1 : A.run u ∈ I.strip ∪ I.base := hAt ⟨u, hu, rfl⟩
    rcases h1 with ⟨z, hz, ez⟩ | ⟨z, hz, ez⟩
    · have e : a u = z := by show value (A.run u) = z; rw [← ez]; rfl
      rw [e]; exact ⟨ez.symm, hz.1.le, hz.2⟩
    · have e : a u = z := by show value (A.run u) = z; rw [← ez]; rfl
      rw [e]
      have hz0 : z.re = 0 := hz
      exact ⟨ez.symm, hz0.ge, hz0.le.trans_lt hIm.2.2.2.1⟩
  have hT1 : ∀ u ∈ Icc (0:ℝ) T, u ∈ Icc (0:ℝ) 1 := fun u hu => ⟨hu.1, hu.2.trans hTI.2.le⟩
  have ainj : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, a u = a v → u = v := fun u hu v hv e =>
    hAs hu hv (by rw [(hrun u hu).1, (hrun v hv).1, e])
  have acont : ContinuousOn a (Icc 0 1) := by
    intro u hu
    have h1 : ContinuousAt value (A.run u) := by
      rw [(hrun u hu).1]; exact IGBlueprint.Lib.N1_1.continuousAt_value _
    exact (h1.comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  have a0 : a 0 = (I.driver:ℂ)*Complex.I := by
    show value (A.run 0) = _
    rw [show A.run 0 = I.start false from hA0]
    rfl
  have actc : ∀ u ∈ Icc (0:ℝ) T, (a u).re = 0 → a u = ((a u).im:ℂ)*Complex.I ∧
      ((u = 0 ∧ (a u).im = I.driver) ∨ (0 < u ∧ (a u).im ∈ Ioo I.force (I.driver+fullTurn))) := by
    intro u hu h0
    have e : a u = ((a u).im:ℂ)*Complex.I := by apply Complex.ext <;> simp [h0]
    refine ⟨e, ?_⟩
    rcases hu.1.lt_or_eq with h1 | h1
    · refine Or.inr ⟨h1, ?_⟩
      have hu1 : u ∈ Ioo (0:ℝ) 1 := ⟨h1, hu.2.trans_lt hTI.2⟩
      have hb : A.run u ∈ I.base := by
        rw [(hrun u (hT1 u hu)).1]; exact ⟨a u, h0, rfl⟩
      obtain ⟨y, hy, ey⟩ := hct u hu1 hb
      have : a u = (y:ℂ)*Complex.I := by show value (A.run u) = _; rw [ey]; rfl
      have : (a u).im = y := by rw [this]; simp
      rw [this]; exact hy
    · refine Or.inl ⟨h1.symm, ?_⟩
      rw [← h1, a0]; simp
  -- the two limit arcs
  have hcs : ∀ y : ℝ, (y:ℂ)*Complex.I ∈ closedStrip J.modulus := fun y => by
    refine ⟨?_, ?_⟩ <;> simp [hm.le]
  have lim : ∀ (y : ℝ) (z : ℂ), Tendsto Φ (𝓝[J.openStrip] ((y:ℂ)*Complex.I)) (𝓝 z) → Φc ((y:ℂ)*Complex.I) = z := by
    intro y z hz
    have hne' : (𝓝[J.openStrip] ((y:ℂ)*Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [strip_closure hm]; exact hcs y)
    have h1 : Tendsto Φc (𝓝[J.openStrip] ((y:ℂ)*Complex.I)) (𝓝 (Φc ((y:ℂ)*Complex.I))) :=
      (hcl.cont _ (hcs y)).mono_left (nhdsWithin_mono _ fun w hw => ⟨hw.1.le, hw.2.le⟩)
    exact tendsto_nhds_unique (h1.congr' (eventuallyEq_nhdsWithin_of_eqOn hcl.eq)) hz
  set F : Curve := A.part 0 T with hF
  have Ftr : F.trace = A.run '' Icc 0 T := N47_3Fin.trace_part A le_rfl hTI.1.le hTI.2.le
  have Fst : F.start = pt ((I.driver:ℂ)*Complex.I) := by
    rw [hF, IGBlueprint.Lib.N1_1J.part_start]; exact hA0
  have Ffin : F.finish = pt (a T) := by
    rw [hF, IGBlueprint.Lib.N1_1J.part_finish]; exact (hrun T ⟨hTI.1.le, hTI.2.le⟩).1
  have Ffinite : ∀ x ∈ F.trace, ∃ u ∈ Icc (0:ℝ) T, x = pt (a u) := by
    rw [Ftr]
    rintro x ⟨u, hu, rfl⟩
    exact ⟨u, hu, (hrun u (hT1 u hu)).1⟩
  have atInf : ∀ (f : ℂ → ℂ), Continuous f → ∀ K : Set Sph, (∀ x ∈ K, ∃ z : ℂ, x = pt z) →
      ContinuousOn (atInfinity f) K := by
    intro f hf K hK x hx
    obtain ⟨z, rfl⟩ := hK x hx
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (atInfinity f ∘ (pt : ℂ → Sph)) z :=
      (OnePoint.continuous_coe.comp hf).continuousAt
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 h1
  -- a segment of the old edge, joined to a curve which starts at its end
  have seg : ∀ (x y : ℝ) (E : Curve), E.start = pt ((y:ℂ)*Complex.I) → ∀ q ∈
      ((((linePiece x y).map (atInfinity fun z => z*Complex.I))).join E).trace,
      (∃ t ∈ uIcc x y, q = pt ((t:ℂ)*Complex.I)) ∨ q ∈ E.trace := by
    intro x y E hE q hq
    have lf : ∀ q ∈ (linePiece x y).trace, ∃ z : ℂ, q = pt z := by
      rw [IGBlueprint.Lib.N46_1.trace_linePiece]
      rintro q ⟨u, rfl⟩
      exact ⟨_, rfl⟩
    have lc := atInf (fun z => z*Complex.I) (by fun_prop) _ lf
    have h1 : ((linePiece x y).map (atInfinity fun z => z*Complex.I)).finish = E.start := by
      rw [N62_6Fin.finish_map' lc, IGBlueprint.Lib.N7_4.linePiece_finish, hE]
      rfl
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join h1, N62_6Fin.trace_map' lc,
      IGBlueprint.Lib.N46_1.trace_linePiece] at hq
    rcases hq with ⟨_, ⟨u, rfl⟩, rfl⟩ | hq
    · refine Or.inl ⟨x + (u:ℝ)*(y-x), ?_, rfl⟩
      have h2 : x + (u:ℝ)*(y-x) ∈ segment ℝ x y := by
        rw [segment_eq_image']
        exact ⟨u, u.2, by simp⟩
      rwa [segment_eq_uIcc] at h2
    · exact Or.inr hq
  set S1 : Set ℂ := {z | z.re = 0 ∧ z.im ∈ Icc I.driver I.force} with hS1
  have val1 : ∀ y ∈ Icc J.driver J.force, Φc ((y:ℂ)*Complex.I) ∈ S1 ∨
      ∃ u ∈ Icc (0:ℝ) T, Φc ((y:ℂ)*Complex.I) = a u := by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hR.2.2.2.2.1 y hy
    rw [lim y z hz']
    rcases seg I.force I.driver F Fst (pt z) hz with ⟨t, ht, e⟩ | h
    · left
      rw [OnePoint.coe_injective e]
      rw [uIcc_of_ge hdf.le] at ht
      exact ⟨by simp, by simpa using ht⟩
    · obtain ⟨u, hu, e⟩ := Ffinite _ h
      exact Or.inr ⟨u, hu, OnePoint.coe_injective e⟩
  have val2 : ∀ y ∈ Icc J.force (J.driver+fullTurn), (∃ t ∈ Icc I.force (I.driver+fullTurn),
        Φc ((y:ℂ)*Complex.I) = (t:ℂ)*Complex.I) ∨
      ∃ u ∈ Icc (0:ℝ) T, Φc ((y:ℂ)*Complex.I) = a u + (fullTurn:ℂ)*Complex.I := by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hR.2.2.2.2.2 y hy
    rw [lim y z hz']
    have dc := atInf (deck 1) (by unfold deck; fun_prop) F.trace
      (fun x hx => by obtain ⟨u, _, e⟩ := Ffinite x hx; exact ⟨_, e⟩)
    have hE : (liftShift F 1).start = pt (((I.driver+fullTurn : ℝ) : ℂ)*Complex.I) := by
      show (F.map (atInfinity (deck 1))).start = _
      rw [N62_6Fin.start_map' dc, Fst]
      show pt (deck 1 ((I.driver:ℂ)*Complex.I)) = _
      unfold deck
      congr 1
      push_cast; ring
    rcases seg I.force (I.driver+fullTurn) (liftShift F 1) hE (pt z) hz with ⟨t, ht, e⟩ | h
    · left
      rw [uIcc_of_le (by linarith [hsI.2])] at ht
      exact ⟨t, ht, OnePoint.coe_injective e⟩
    · right
      change pt z ∈ (F.map (atInfinity (deck 1))).trace at h
      rw [N62_6Fin.trace_map' dc] at h
      obtain ⟨x, hx, e⟩ := h
      obtain ⟨u, hu, rfl⟩ := Ffinite x hx
      refine ⟨u, hu, ?_⟩
      have h1 : deck 1 (a u) = z := OnePoint.coe_injective e
      rw [← h1]; unfold deck; push_cast; ring
  have hdrv : Φc ((J.driver:ℂ)*Complex.I) = a T := by
    have h1 := hR.2.2.2.1
    rw [Ffin] at h1
    exact lim _ _ h1
  -- the image of the force mark
  set w0 : ℂ := Φc ((J.force:ℂ)*Complex.I) with hw0
  set tp : ℝ := w0.im with htp
  have ew : w0 = (tp:ℂ)*Complex.I := by apply Complex.ext <;> simp [hre, htp]
  have htpf : tp ≠ I.force := fun e => hne (by rw [ew, e])
  have mJ1 : J.force ∈ Icc J.driver J.force := ⟨hJdf.le, le_rfl⟩
  have mJ2 : J.force ∈ Icc J.force (J.driver+fullTurn) := ⟨le_rfl, by linarith [hsJ.2]⟩
  have hw0c : ∀ v ∈ Icc (0:ℝ) T, w0 = a v + (fullTurn:ℂ)*Complex.I →
      (v = 0 ∧ tp = I.driver + fullTurn) ∨ (0 < v ∧ tp - fullTurn ∈ Ioo I.force (I.driver+fullTurn)) := by
    intro v hv e
    have h0 : (a v).re = 0 := by
      have := congrArg Complex.re e
      rw [hre] at this
      simpa using this.symm
    have him : (a v).im = tp - fullTurn := by
      have := congrArg Complex.im e
      simp at this
      rw [htp]; linarith
    rcases (actc v hv h0).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by linarith⟩
    · exact Or.inr ⟨h1, him ▸ h2⟩
  have hw0a : ∀ s ∈ Icc (0:ℝ) T, w0 = a s → (s = 0 ∧ tp = I.driver) ∨ (0 < s ∧ tp ∈ Ioo I.force (I.driver+fullTurn)) := by
    intro s hs e
    have h0 : (a s).re = 0 := by rw [← e, hre]
    have him : (a s).im = tp := by rw [← e]
    rw [← him]
    exact (actc s hs h0).2
  have step1 : tp ∈ Ioo I.force (I.driver+fullTurn) ∧ ∃ s ∈ Ioc 0 T, a s = w0 := by
    have h2 := val2 J.force mJ2
    rw [← hw0] at h2
    have h1 := val1 J.force mJ1
    rw [← hw0] at h1
    rcases h1 with h1 | ⟨s, hs, es⟩
    · exfalso
      have h1' : tp ∈ Icc I.driver I.force := h1.2
      rcases h2 with ⟨t, ht, e⟩ | ⟨v, hv, e⟩
      · have : tp = t := by rw [htp, e]; simp
        exact htpf (le_antisymm h1'.2 (this ▸ ht.1))
      · rcases hw0c v hv e with ⟨_, h⟩ | ⟨_, h⟩
        · linarith [h1'.2, hsI.2]
        · have hf : (0:ℝ) < fullTurn := by linarith [hsI.1, hsI.2]
          linarith [h.1, h1'.2]
    · have hf : (0:ℝ) < fullTurn := by linarith [hsI.1, hsI.2]
      have hsT := hw0a s hs es
      have htp2 : tp ∈ Ioo I.force (I.driver+fullTurn) ∧ 0 < s := by
        rcases h2 with ⟨t, ht, e⟩ | ⟨v, hv, e⟩
        · have et : tp = t := by rw [htp, e]; simp
          rcases hsT with ⟨_, h⟩ | ⟨h, h'⟩
          · exfalso; linarith [ht.1]
          · exact ⟨h', h⟩
        · rcases hsT with ⟨_, h⟩ | ⟨h, h'⟩
          · exfalso
            rcases hw0c v hv e with ⟨_, g⟩ | ⟨_, g⟩
            · linarith
            · linarith [g.1, hsI.2]
          · exfalso
            rcases hw0c v hv e with ⟨_, g⟩ | ⟨_, g⟩
            · linarith [h'.2]
            · linarith [g.1, h'.2]
      exact ⟨htp2.1, s, ⟨htp2.2, hs.2⟩, es.symm⟩
  obtain ⟨htpI, s, hs, es⟩ := step1
  have hsT1 : s ∈ Icc (0:ℝ) 1 := hT1 s ⟨hs.1.le, hs.2⟩
  have ep : w0 = a s := es.symm
  -- the data of the paths
  have hc' : ContinuousOn Φc {w | w.re ∈ Icc 0 J.modulus} := hcl.cont
  have hre' : ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → 0 ≤ (Φc w).re := fun w hw => (hcl.maps w hw).1
  have hM' : ∀ w : ℂ, w.re ∈ Icc 0 J.modulus → |(Φc w).im - w.im| ≤ M := hM0
  have hmaps : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip := fun w hw => (hR.2.1 w hw).1
  have hinj := reads_inj hIm hJ hcl hmaps
  have hpos : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → 0 < (Φc w).re := by
    intro w hw
    have hw' : w ∈ J.openStrip := hw
    rw [hcl.eq hw']
    exact (hmaps w hw').1
  -- the line, read by `I`, lies on the stub of `J`
  have acs : ∀ u ∈ Icc (0:ℝ) T, a u ∈ closedStrip I.modulus := fun u hu =>
    ⟨(hrun u (hT1 u hu)).2.1, (hrun u (hT1 u hu)).2.2.le⟩
  have onstub : ∀ u ∈ Icc (0:ℝ) T, I.logPoint (a u) ∈ J.stub.trace := by
    intro u hu
    have gc : ContinuousOn (I.logPoint ∘ value) F.trace := by
      have h1 : F.trace ⊆ pt '' closedStrip I.modulus := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Ffinite x hx
        exact ⟨_, acs v hv, rfl⟩
      refine ContinuousOn.mono ?_ h1
      have hind : IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
      rw [hind.continuousOn_image_iff]
      exact (logPoint_cont hIm).congr fun w _ => rfl
    have hj : I.stub.finish = (phys I F).start := by
      show I.stub.finish = (F.map (I.logPoint ∘ value)).start
      rw [N62_6Fin.start_map' gc, Fst]
      exact hIm.2.2.2.2.2.1.symm
    rw [hstub, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj]
    refine Or.inr ?_
    show _ ∈ (F.map (I.logPoint ∘ value)).trace
    rw [N62_6Fin.trace_map' gc]
    refine ⟨pt (a u), ?_, rfl⟩
    rw [Ftr]
    exact ⟨u, hu, (hrun u (hT1 u hu)).1⟩
  have inreg : ∀ w ∈ J.openStrip, J.logPoint w ∉ J.stub.trace := by
    intro w hw h
    have h1 := (logPoint_mem hJ hw).2
    exact h1 fun h2 => (connectedComponentIn_subset _ _ h2) h
  have hpole : pole ∉ J.stub.trace := by
    intro h
    have hw : ((J.modulus/2 : ℝ) : ℂ) ∈ J.openStrip := by
      show ((J.modulus/2 : ℝ) : ℂ).re ∈ Ioo 0 J.modulus
      rw [Complex.ofReal_re]; constructor <;> linarith
    refine (logPoint_mem hJ hw).2 ?_
    show _ ∈ (connectedComponentIn J.stub.traceᶜ pole)ᶜ
    rw [connectedComponentIn_eq_empty (show pole ∉ J.stub.traceᶜ from fun h' => h' h)]
    simp
  have avoid : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → ∀ u ∈ Icc (0:ℝ) T, Φc w ≠ a u := by
    intro w hw u hu e
    have hw' : w ∈ J.openStrip := hw
    refine inreg w hw' ?_
    rw [← hcl.comm w ⟨hw.1.le, hw.2.le⟩, e]
    exact onstub u hu
  have noI : ∀ w : ℂ, w.re ∈ Ioo 0 J.modulus → ∀ x : ℝ, Φc w ≠ (x:ℂ)*Complex.I := fun w hw x e => by
    have := hpos w hw
    rw [e] at this
    simp at this
  obtain ⟨R, hR0⟩ := (isCompact_Icc.image_of_continuousOn acont).isBounded.exists_norm_le
  have aR : ∀ u ∈ Icc (0:ℝ) 1, |(a u).im| ≤ R := fun u hu =>
    (Complex.abs_im_le_norm _).trans (hR0 _ ⟨u, hu, rfl⟩)
  have R0 : 0 ≤ R := (abs_nonneg _).trans (aR 0 ⟨le_rfl, zero_le_one⟩)
  have acomp : ∀ u ∈ Icc (0:ℝ) T, IsCompact (a '' Icc 0 u) ∧ IsPreconnected (a '' Icc 0 u) ∧
      (∀ z ∈ a '' Icc 0 u, 0 ≤ z.re) := by
    intro u hu
    have h1 : Icc (0:ℝ) u ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (hT1 u hu).2
    refine ⟨isCompact_Icc.image_of_continuousOn (acont.mono h1), isPreconnected_Icc.image _ (acont.mono h1), ?_⟩
    rintro z ⟨v, hv, rfl⟩
    exact (hrun v (h1 hv)).2.1
  -- the image of the force mark is the highest contact
  have maxi : ∀ u ∈ Icc (0:ℝ) T, ∀ y : ℝ, a u = (y:ℂ)*Complex.I → y ≤ tp := by
    intro u hu y eu
    by_contra hy
    rw [not_le] at hy
    have h0 : (a u).re = 0 := by rw [eu]; simp
    have him : (a u).im = y := by rw [eu]; simp
    have yI : y ∈ Ioo I.force (I.driver+fullTurn) := by
      rcases (actc u hu h0).2 with ⟨_, h⟩ | ⟨_, h⟩
      · exfalso; linarith [htpI.1]
      · exact him ▸ h
    rcases lt_trichotomy u s with hus | hus | hus
    · set B : ℝ := |J.force| + |M| + R + 1 with hB
      obtain ⟨U, H, Uc, Up, Ure, Ub, UH, hH, Uch⟩ := access hm hc' hre' hM' 1 (Or.inl rfl) J.force B
      obtain ⟨Cc, Cp, Cre⟩ := acomp u hu
      rw [← hw0, ew] at Ub
      have yR : y ≤ R := him ▸ (le_abs_self _).trans (aR u (hT1 u hu))
      have := abs_nonneg J.force
      have := abs_nonneg M
      obtain ⟨z, hzC, hzU⟩ := chords_right' Cc Cp Cre Uc Up Ure (α := I.driver) (β := y) (s := tp) (e := H)
        ⟨0, ⟨le_rfl, hu.1⟩, a0⟩ ⟨u, ⟨hu.1, le_rfl⟩, eu⟩ Ub UH (by linarith [htpI.1]) hy
        (Or.inr (by linarith))
      obtain ⟨v, hv, ev⟩ := hzC
      have hvT : v ∈ Icc (0:ℝ) T := ⟨hv.1, hv.2.trans hu.2⟩
      rcases Uch z hzU with e | ⟨w, hw, _, e⟩ | e
      · rw [← hw0, ep, ← ev] at e
        have := ainj v (hT1 v hvT) s hsT1 e
        exact absurd (this ▸ hv.2) (not_le.2 hus)
      · exact avoid w hw v hvT (by rw [ev, e])
      · rw [one_mul, ← ev] at e
        linarith [(le_abs_self (a v).im).trans (aR v (hT1 v hvT))]
    · have : a u = w0 := by rw [hus, es]
      rw [eu, ew] at this
      exact hy.ne' (pt_mul_I_inj (congrArg pt this))
    · set K : Set ℂ := (fun y : ℝ => Φc ((y:ℂ)*Complex.I)) '' Icc J.driver J.force with hK
      have Kp : IsPreconnected K := by
        refine isPreconnected_Icc.image _ (hcl.cont.comp (Continuous.continuousOn (by fun_prop)) ?_)
        exact fun y _ => hcs y
      have hTmem : T ∈ Icc (0:ℝ) 1 := ⟨hTI.1.le, hTI.2.le⟩
      have S1c : IsClosed S1 := by
        refine IsClosed.inter (isClosed_eq Complex.continuous_re continuous_const) ?_
        exact isClosed_Icc.preimage Complex.continuous_im
      have c1 : IsClosed (S1 ∪ a '' Icc 0 u) := S1c.union (acomp u hu).1.isClosed
      have c2 : IsClosed (a '' Icc u T) :=
        (isCompact_Icc.image_of_continuousOn (acont.mono (Icc_subset_Icc hu.1 hTI.2.le))).isClosed
      have cov : K ⊆ (S1 ∪ a '' Icc 0 u) ∪ a '' Icc u T := by
        rintro z ⟨y', hy', rfl⟩
        rcases val1 y' hy' with h | ⟨v, hv, e⟩
        · exact Or.inl (Or.inl h)
        · rcases le_total v u with h | h
          · exact Or.inl (Or.inr ⟨v, ⟨hv.1, h⟩, e.symm⟩)
          · exact Or.inr ⟨v, ⟨h, hv.2⟩, e.symm⟩
      have n1 : (K ∩ (S1 ∪ a '' Icc 0 u)).Nonempty :=
        ⟨w0, ⟨J.force, mJ1, rfl⟩, Or.inr ⟨s, ⟨hs.1.le, hus.le⟩, es⟩⟩
      have n2 : (K ∩ a '' Icc u T).Nonempty :=
        ⟨a T, ⟨J.driver, ⟨le_rfl, hJdf.le⟩, hdrv⟩, T, ⟨hu.2, le_rfl⟩, rfl⟩
      obtain ⟨z, ⟨y0, hy0, ey0⟩, hz1, v, hv, ev⟩ := isPreconnected_closed_iff.1 Kp _ _ c1 c2 cov n1 n2
      have hvT : v ∈ Icc (0:ℝ) T := ⟨hu.1.trans hv.1, hv.2⟩
      have hvu : v = u := by
        rcases hz1 with h | ⟨v', hv', ev'⟩
        · exfalso
          have h0' : (a v).re = 0 := by rw [ev]; exact h.1
          rcases (actc v hvT h0').2 with ⟨g, _⟩ | ⟨_, g⟩
          · exact absurd (g ▸ hv.1) (not_le.2 (lt_of_le_of_lt hs.1.le hus))
          · rw [ev] at g
            linarith [g.1, h.2.2]
        · have := ainj v' ⟨hv'.1, hv'.2.trans (hT1 u hu).2⟩ v (hT1 v hvT) (ev'.trans ev.symm)
          exact le_antisymm (this ▸ hv'.2) hv.1
      have hyu : Φc ((y0:ℂ)*Complex.I) = (y:ℂ)*Complex.I := by
        rw [← eu, ← hvu, ev]; exact ey0
      rcases hy0.2.lt_or_eq with h | h
      · have := edge_order hm hc' hre' hM' hinj hpos h hyu (hw0.symm.trans ew)
        exact absurd this (not_le.2 hy)
      · rw [h, ← hw0, ew] at hyu
        exact hy.ne (pt_mul_I_inj (congrArg pt hyu))
  -- and line 1 is there before the growth time
  have hsT : s < T := by
    refine lt_of_le_of_ne hs.2 fun hsT => ?_
    have hTmem : T ∈ Icc (0:ℝ) T := ⟨hTI.1.le, le_rfl⟩
    have haT : a T = (tp:ℂ)*Complex.I := by rw [← hsT, es, ew]
    have hd' : Φc ((J.driver:ℂ)*Complex.I) = (tp:ℂ)*Complex.I := hdrv.trans haT
    have allc : ∀ y0 ∈ Ioo J.driver J.force, Φc ((y0:ℂ)*Complex.I) = (tp:ℂ)*Complex.I := by
      intro y0 hy0
      have onI : ∀ P : ℝ, Φc ((y0:ℂ)*Complex.I) = (P:ℂ)*Complex.I → tp ≤ P := fun P e =>
        edge_order hm hc' hre' hM' hinj hpos hy0.1 hd' e
      rcases val1 y0 ⟨hy0.1.le, hy0.2.le⟩ with h | ⟨v, hv, ev⟩
      · exfalso
        have e : Φc ((y0:ℂ)*Complex.I) = ((Φc ((y0:ℂ)*Complex.I)).im:ℂ)*Complex.I := by
          apply Complex.ext <;> simp [h.1]
        linarith [onI _ e, h.2.2, htpI.1]
      rcases (hrun v (hT1 v hv)).2.1.lt_or_eq with hpv | h0
      swap
      · have e := (actc v hv h0.symm).1
        rw [ev, e]
        have h1 := onI _ (ev.trans e)
        have h2 := maxi v hv _ e
        rw [le_antisymm h2 h1]
      exfalso
      have hvlt : v < T := by
        refine lt_of_le_of_ne hv.2 fun h => ?_
        rw [h, haT] at hpv
        simp at hpv
      set B : ℝ := |J.driver| + |y0| + |M| + R + |tp| + |I.driver| + 1 with hB
      have := abs_nonneg J.driver
      have := abs_nonneg y0
      have := abs_nonneg M
      have := abs_nonneg tp
      have := abs_nonneg I.driver
      obtain ⟨U, H, Uc, Up, Ure, Ub, UH, hH, Uch⟩ := access hm hc' hre' hM' 1 (Or.inl rfl) y0 B
      obtain ⟨D, L, Dc, Dp, Dre, Db, DL, hL, Dch⟩ := access hm hc' hre' hM' (-1) (Or.inr rfl) J.driver B
      obtain ⟨Cc, Cp, Cre⟩ := acomp v hv
      rw [hd'] at Db
      have Cp' : IsPreconnected (a '' Icc 0 v ∪ U) :=
        IsPreconnected.union (a v) ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩ (ev ▸ Ub) Cp Up
      obtain ⟨z, hzC, hzD⟩ := chords_right' (C := a '' Icc 0 v ∪ U) (N := D) (Cc.union Uc) Cp'
        (fun z hz => hz.elim (Cre z) (Ure z)) Dc Dp Dre (α := I.driver) (β := H) (s := tp) (e := L)
        (Or.inl ⟨0, ⟨le_rfl, hv.1⟩, a0⟩) (Or.inr UH) Db DL (by linarith [htpI.1])
        (by linarith [le_abs_self tp]) (Or.inl (by linarith [neg_abs_le I.driver]))
      rcases hzC with ⟨v', hv', ev'⟩ | hzU
      · have hv'T : v' ∈ Icc (0:ℝ) T := ⟨hv'.1, hv'.2.trans hv.2⟩
        rcases Dch z hzD with e | ⟨w, hw, _, e⟩ | e
        · rw [hd', ← haT, ← ev'] at e
          have := ainj v' (hT1 v' hv'T) T ⟨hTI.1.le, hTI.2.le⟩ e
          exact absurd (this ▸ hv'.2) (not_le.2 hvlt)
        · exact avoid w hw v' hv'T (by rw [ev', e])
        · rw [← ev'] at e
          linarith [(neg_abs_le (a v').im), aR v' (hT1 v' hv'T)]
      · refine paths_apart hM' hinj hy0.1 (B := B) (by linarith) ?_ ?_ ?_ ⟨le_rfl, hm.le⟩ (Dch z hzD) (Uch z hzU)
        · intro w hw
          rw [hd']
          exact noI w hw tp
        · intro w hw
          rw [ev]
          exact avoid w hw v hv
        · rw [hd', ev]
          intro e
          rw [← e] at hpv
          simp at hpv
    have hstub' := onstub T hTmem
    obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : I.logPoint (a T) = pole => hpole (h ▸ hstub'))
    refine not_const_edge hJ c hJdf fun y hy => ?_
    rw [← hcl.comm _ (hcs y), allc y hy, ← haT]
    exact hc.symm
  refine ⟨tp, htpI, ew, ⟨s, ⟨hs.1, hsT⟩, ?_⟩, fun u hu y e => ?_⟩
  · rw [(hrun s hsT1).1, es, ew]
  · refine maxi u hu y ?_
    show value (A.run u) = _
    rw [e]; rfl

/-- `LemmaO` over the two one-line-contact lemmas. -/
theorem lemmaO_of_two (p : PairParameters) (hp : p.good) (h1 : LineOneArc p) (h2 : TouchOrder p) : LemmaO p :=
  lemmaO_of_three p hp h1 h2 (forceImage p)

#print axioms forceImage
end IGBlueprint.Root79Line2
