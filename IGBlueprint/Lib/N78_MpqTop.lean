import IGBlueprint.Lib.N78_MpqBef
import IGBlueprint.Lib.N78_MpqCel
import IGBlueprint.Lib.N78_MpqExt

/-!
# Node 78.1, pockets: `E3.pocket_reach`

A point of the moving path which lies in the gap of the held path is in a chamber: continue the two arcs of the held path along the right edge to the end of the moving
path. They stay on the two sides of it, so its point is between them, and the cell of this point between the two lines (`cell_chart`) is the chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mpq

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Piece (below_of_up below_of_down up_range down_range mem_up_of_closure mem_down_of_closure side_of_preconnected)
open IGBlueprint.Piece.N77_4 (Cross extPath extPath_mid extPath_left extPath_right uc mem_range_extPath)
open IGBlueprint.Piece.N78_LastChamber (Path Held Bank)

variable {m F h₀ h : ℝ} {u v β : ℝ → ℂ}

theorem far_low (B : Bank m h β) {w : ℂ} (h1 : m ≤ w.re) (h2 : w.im ≤ h) : w ∈ closure (downSet β) := by
  rcases h2.eq_or_lt with e | e
  · exact down_range B.line ((B.far w h1).2 e)
  · refine subset_closure (B.line.mem_downSet_of_ray fun t ht r => ?_)
    have := (B.far _ (by simpa using h1)).1 r
    simp at this
    linarith

theorem far_high (B : Bank m h β) {w : ℂ} (h1 : m ≤ w.re) (h2 : h ≤ w.im) : w ∈ closure (upSet β) := by
  rcases h2.eq_or_lt with e | e
  · exact up_range B.line ((B.far w h1).2 e.symm)
  · refine subset_closure (B.line.mem_upSet_of_ray fun t ht r => ?_)
    have := (B.far _ (by simpa using h1)).1 r
    simp at this
    linarith

/-- The continued line is the old one, up to points on and beyond the right edge. -/
theorem Ends.sub (E : Ends m F h₀ h u v) (P : Path m F h₀ u) {w : ℂ} (r : w ∈ range (extPath v)) :
    w ∈ range (extPath u) ∨ m ≤ w.re ∧ w.im ∈ uIcc h₀ h := by
  rcases mem_range_extPath.1 r with ⟨s, hs, e⟩ | r | ⟨s, hs, e⟩
  · exact Or.inl (mem_range_extPath.2 (Or.inl ⟨s, hs, by rw [P.zero, ← E.cross.zero, e]⟩))
  · rw [E.image] at r
    rcases r with r | r
    · exact Or.inl (mem_range_extPath.2 (Or.inr (Or.inl r)))
    · exact Or.inr ⟨r.1.ge, r.2⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← e, E.last]; simpa using hs
    · rw [← e, E.last]; simp

/-- Inside the open strip a point of the line of an arc is on the arc. -/
theorem on_arc (C : Cross m F u) {w : ℂ} (hw : w.re ∈ Ioo 0 m) (r : w ∈ range (extPath u)) : w ∈ u '' Icc 0 1 := by
  rcases mem_range_extPath.1 r with ⟨s, hs, e⟩ | r | ⟨s, hs, e⟩
  · have := hw.1; rw [← e, C.zero] at this; simp at this; linarith
  · exact r
  · have := hw.2; rw [← e, Complex.add_re, C.one, Complex.ofReal_re] at this; linarith

/-- A point of the continued arc off the right edge is on the old arc; one on this edge has a height between the two ends. -/
theorem Ends.arc (E : Ends m F h₀ h u v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (v t ∈ u '' Icc 0 1) ∨ (v t).re = m ∧ (v t).im ∈ uIcc h₀ h := by
  have := mem_image_of_mem v ht
  rwa [E.image] at this

theorem Ends.height (E : Ends m F h₀ h u v) (P : Path m F h₀ u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hm : (v t).re = m) : (v t).im ∈ uIcc h₀ h := by
  rcases E.arc ht with ⟨r, hr, e⟩ | h
  · have := P.far r hr (by rw [e, hm])
    rw [← e, this, P.top]
    exact left_mem_uIcc
  · exact h.2

theorem Ends.old (E : Ends m F h₀ h u v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hm : (v t).re ≠ m) : v t ∈ u '' Icc 0 1 :=
  (E.arc ht).resolve_right fun h => hm h.1

/-- The order of two points of the old arc is the one of the times of the continued arc. -/
theorem Ends.order (E : Ends m F h₀ h u v) {r₀ r₁ x₀ x₁ : ℝ} (h0 : r₀ ∈ Icc (0:ℝ) 1) (h1 : r₁ ∈ Icc (0:ℝ) 1) (k0 : x₀ ∈ Icc (0:ℝ) 1) (k1 : x₁ ∈ Icc (0:ℝ) 1)
    (e0 : u r₀ = v x₀) (e1 : u r₁ = v x₁) (lt : x₀ < x₁) : r₀ < r₁ := by
  obtain ⟨ρ, hρ, H⟩ := E.time
  have mem : ∀ r ∈ Icc (0:ℝ) 1, ρ * r ∈ Icc (0:ℝ) 1 := fun r hr => unitInterval.mul_mem ⟨hρ.1.le, hρ.2⟩ hr
  have q0 := E.cross.inj (mem _ h0) k0 ((H _ h0).trans e0)
  have q1 := E.cross.inj (mem _ h1) k1 ((H _ h1).trans e1)
  rw [← q0, ← q1] at lt
  exact lt_of_mul_lt_mul_left lt hρ.1.le

variable {I : AnnularCut} {A X : Curve} {s : Bool} {h₁ : ℝ} {b c a₀ a₁ : ℝ → ℂ}

/-- The chamber of a point of the moving path in the gap. -/
theorem Fr.reach (R : Fr I A X s F h₀ h₁ b c a₀ a₁) (hm : 0 < I.modulus) {t : ℝ} (hz : uc X t ∈ I.gap A s) (re : (uc X t).re ∈ Ioo 0 I.modulus) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ D ∈ I.disks A s, pt (uc X t) ∈ D.U := by
  obtain ⟨σ, hX⟩ := R.held
  set m := I.modulus with hmdef
  set z := uc X t with hzdef
  set x := extPath (uc X) with hx
  set h := (uc X 1).im with hh
  have Bx : Bank m h x := (hX.path hm).bank hm
  have Bb := R.pb.bank hm
  have Bc := R.pc.bank hm
  obtain ⟨b', Eb⟩ := exists_ends R.pb hm h
  obtain ⟨c', Ec⟩ := exists_ends R.pc hm h
  set f := extPath b' with hf
  set g := extPath c' with hg
  have Lf : ProperLine f := Eb.cross.properLine hm
  have Lg : ProperLine g := Ec.cross.properLine hm
  have ub : uIcc h₀ h = Icc h₀ h := uIcc_of_le R.heights.1
  have uc' : uIcc h₁ h = Icc h h₁ := uIcc_of_ge R.heights.2
  have fx : Below f x := below_of_down Lf Bx.line fun w r => by
    rcases Eb.sub R.pb r with r | ⟨r1, r2⟩
    · exact R.low r
    · exact far_low Bx r1 (ub ▸ r2).2
  have xg : Below x g := below_of_up Bx.line Lg fun w r => by
    rcases Ec.sub R.pc r with r | ⟨r1, r2⟩
    · exact R.high r
    · exact far_high Bx r1 (uc' ▸ r2).1
  have bf : Below (extPath b) f := below_of_up Bb.line Lf fun w r => by
    rcases Eb.sub R.pb r with r | ⟨r1, r2⟩
    · exact up_range Bb.line r
    · exact far_high Bb r1 (ub ▸ r2).1
  have gc : Below g (extPath c) := below_of_down Lg Bc.line fun w r => by
    rcases Ec.sub R.pc r with r | ⟨r1, r2⟩
    · exact down_range Bc.line r
    · exact far_low Bc r1 (uc' ▸ r2).2
  -- inside the strip the lines are the arcs
  have fb : ∀ w : ℂ, w.re ∈ Ioo 0 m → w ∈ range f → w ∈ b '' Icc 0 1 := fun w hw r =>
    on_arc R.pb.toCross hw ((Eb.sub R.pb r).resolve_right fun h => absurd h.1 (not_le.2 hw.2))
  have gc' : ∀ w : ℂ, w.re ∈ Ioo 0 m → w ∈ range g → w ∈ c '' Icc 0 1 := fun w hw r =>
    on_arc R.pc.toCross hw ((Ec.sub R.pc r).resolve_right fun h => absurd h.1 (not_le.2 hw.2))
  have inb : ∀ w ∈ b '' Icc 0 1, w ∈ range (extPath b) := fun w hw => mem_range_extPath.2 (Or.inr (Or.inl hw))
  have inc : ∀ w ∈ c '' Icc 0 1, w ∈ range (extPath c) := fun w hw => mem_range_extPath.2 (Or.inr (Or.inl hw))
  rw [R.gap] at hz
  have zb : z ∉ b '' Icc 0 1 := fun q => by
    have := R.onb z re.1 (inb z q)
    exact Set.disjoint_left.1 R.l0.sides.2.2.1 hz.1 (by_contra fun hn => by
      have q : z ∈ upSet a₀ ∪ downSet a₀ := Or.inl hz.1
      rw [R.l0.sides.2.2.2.1] at q
      exact q this)
  have zc : z ∉ c '' Icc 0 1 := fun q => by
    have := R.onc z re.1 (inc z q)
    have q : z ∈ upSet a₁ ∪ downSet a₁ := Or.inr hz.2
    rw [R.l1.sides.2.2.2.1] at q
    exact q this
  have zx : z ∈ range x := ⟨t, extPath_mid _ ht⟩
  have zf : z ∈ upSet f := mem_up_of_closure Lf (closure_mono fx.2 (up_range Bx.line zx)) fun r => zb (fb z re r)
  have zg : z ∈ downSet g := mem_down_of_closure Lg (closure_mono xg.1 (down_range Bx.line zx)) fun r => zc (gc' z re r)
  -- the cell
  obtain ⟨x₀, x₁, y₀, y₁, h0, h01, h1, k0, k1, e0, e1, k, ch⟩ := cell_chart Lf Lg (fx.trans xg)
    (fun s hs => by rw [hf, hg, extPath_left _ hs, extPath_left _ hs, Eb.cross.zero, Ec.cross.zero])
    (fun s hs => by rw [hf, hg, extPath_right _ hs, extPath_right _ hs, Eb.last, Ec.last]) (z := z) ⟨zf, zg⟩
  set W := connectedComponentIn (N29_5Fin.Gap f g) z with hW
  have Wgap : W ⊆ upSet f ∩ downSet g := connectedComponentIn_subset _ _
  have Wstrip : W ⊆ {w : ℂ | w.re ∈ Ioo 0 m} := Wgap.trans
    (strip_of hm Eb.cross Ec.cross (h := h) (by rw [Eb.last]; simp) (by rw [Ec.last]; simp))
  have Wz : z ∈ W := mem_connectedComponentIn ⟨zf, zg⟩
  have m0 : x₀ ∈ Icc (0:ℝ) 1 := ⟨h0, h01.le.trans h1⟩
  have m1 : x₁ ∈ Icc (0:ℝ) 1 := ⟨h0.trans h01.le, h1⟩
  have f0 : f x₀ = b' x₀ := extPath_mid _ m0
  have f1 : f x₁ = b' x₁ := extPath_mid _ m1
  rw [f0, f1] at ch
  rw [f0, show g y₀ = c' y₀ from extPath_mid _ k0] at e0
  rw [f1, show g y₁ = c' y₁ from extPath_mid _ k1] at e1
  have ptinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have offb : ∀ w ∈ W, w ∉ b '' Icc 0 1 := fun w hw r => by
    have q : w ∈ upSet (extPath b) ∪ downSet (extPath b) := Or.inl (bf.2 (Wgap hw).1)
    rw [Bb.line.sides.2.2.2.1] at q
    exact q (inb w r)
  have offc : ∀ w ∈ W, w ∉ c '' Icc 0 1 := fun w hw r => by
    have q : w ∈ upSet (extPath c) ∪ downSet (extPath c) := Or.inr (gc.1 (Wgap hw).2)
    rw [Bc.line.sides.2.2.2.1] at q
    exact q (inc w r)
  set S : Set Sph := I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) with hS
  have WS : pt '' W ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨w, Wstrip hw, rfl⟩, ?_⟩
    rw [R.first, R.second]
    rintro (⟨w', q, e⟩ | ⟨w', q, e⟩)
    · exact offb w hw (ptinj e ▸ q)
    · exact offc w hw (ptinj e ▸ q)
  have zS : pt z ∈ S := WS (mem_image_of_mem pt Wz)
  have comp : pt '' W = connectedComponentIn S (pt z) := by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem pt Wz) WS) ?_
    set K := connectedComponentIn S (pt z) with hK
    have KS : K ⊆ S := connectedComponentIn_subset _ _
    have Kr : K ⊆ range pt := fun q hq => by
      obtain ⟨w, -, e⟩ := (KS hq).1
      exact ⟨w, e⟩
    have Vc : IsPreconnected (pt ⁻¹' K) := isPreconnected_connectedComponentIn.preimage_of_isOpenMap ptinj popen Kr
    have Vz : z ∈ pt ⁻¹' K := mem_connectedComponentIn zS
    have Vs : ∀ w ∈ pt ⁻¹' K, w.re ∈ Ioo 0 m ∧ w ∉ b '' Icc 0 1 ∧ w ∉ c '' Icc 0 1 := fun w hw => by
      obtain ⟨⟨w', q, e⟩, off⟩ := KS hw
      rw [R.first, R.second] at off
      exact ⟨ptinj e ▸ q, fun r => off (Or.inl (mem_image_of_mem pt r)), fun r => off (Or.inr (mem_image_of_mem pt r))⟩
    have V1 : pt ⁻¹' K ⊆ upSet f := (side_of_preconnected Lf Vc fun w hw r => (Vs w hw).2.1 (fb w (Vs w hw).1 r)).resolve_right
      fun q => Set.disjoint_left.1 Lf.sides.2.2.1 zf (q Vz)
    have V2 : pt ⁻¹' K ⊆ downSet g := (side_of_preconnected Lg Vc fun w hw r => (Vs w hw).2.2 (gc' w (Vs w hw).1 r)).resolve_left
      fun q => Set.disjoint_left.1 Lg.sides.2.2.1 (q Vz) zg
    have VW : pt ⁻¹' K ⊆ W := Vc.subset_connectedComponentIn Vz fun w hw => ⟨V1 hw, V2 hw⟩
    rw [← image_preimage_eq_of_subset Kr]
    exact image_mono VW
  -- the ends
  have both : ∀ {x y : ℝ}, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → b' x = c' y → (b' x).re ≠ m → b' x ∈ b '' Icc 0 1 ∧ b' x ∈ c '' Icc 0 1 :=
    fun hx hy e ne => ⟨Eb.old hx ne, e ▸ Ec.old hy (e ▸ ne)⟩
  have ne0 : (b' x₀).re ≠ m := fun q => by
    have q1 := ub ▸ Eb.height R.pb m0 q
    have q2 := uc' ▸ Ec.height R.pc k0 (e0 ▸ q)
    rw [← e0] at q2
    have : b' x₀ = b' 1 := by rw [Eb.last]; exact edge_eq q (le_antisymm q1.2 q2.1)
    have := Eb.cross.inj m0 (right_mem_Icc.2 zero_le_one) this
    linarith
  have tr : ∀ w, w ∈ b '' Icc 0 1 ∧ w ∈ c '' Icc 0 1 → pt w ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace := fun w hw => by
    rw [R.first, R.second]
    exact ⟨mem_image_of_mem pt hw.1, mem_image_of_mem pt hw.2⟩
  have p0 := both m0 k0 e0 ne0
  refine ⟨⟨pt '' W, pt (b' x₀), pt (b' x₁)⟩, ⟨⟨pt z, zS, comp⟩, ⟨k, ch⟩, ?_, tr _ p0, ?_⟩, mem_image_of_mem pt Wz⟩
  · show pt '' W ⊆ pt '' I.gap A s
    rw [R.gap]
    exact image_mono fun w hw => ⟨R.leb.2 (bf.2 (Wgap hw).1), R.lec.1 (gc.1 (Wgap hw).2)⟩
  · by_cases q : (b' x₁).re = m
    · exact Or.inl ⟨_, q, rfl⟩
    · have p1 := both m1 k1 e1 q
      refine Or.inr ⟨tr _ p1, ?_⟩
      show (I.pieces A s).1.firstTime {pt (b' x₀)} < (I.pieces A s).1.firstTime {pt (b' x₁)}
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | lt
      · have t0 := (N17_2Step.firstTime_spec (tr _ p0).1).2
        have t1 := (N17_2Step.firstTime_spec (tr _ p1).1).2
        rw [← e, t1] at t0
        have := Eb.cross.inj m1 m0 (ptinj t0)
        linarith
      · obtain ⟨r₀, hr₀, q₀⟩ := p0.1
        obtain ⟨r₁, hr₁, q₁⟩ := p1.1
        rw [← q₀, ← q₁] at lt
        have := IGBlueprint.Piece.order_of_times (B := (I.pieces A s).1) (g := pt ∘ b) (OnePoint.continuous_coe.comp_continuousOn R.pb.cont)
          (ptinj.comp_injOn R.pb.inj) (by rw [R.first, image_comp]) (by rw [R.start, Function.comp, R.pb.zero]) hr₁ hr₀ lt
        exact absurd (Eb.order hr₀ hr₁ m0 m1 q₀ q₁ h01) (not_lt.2 this.le)

end IGBlueprint.Lib.N78_Mpq

namespace IGBlueprint.E3
open AnnularCut IGBlueprint.Lib.N78_Mpq

theorem pocket_reach (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus →
      (∃ b ∈ B.trace, ∃ k : ℤ, z = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) →
      ∃ D ∈ I.disks A s, pt z ∈ D.U := by
  rintro z hz re ⟨_, ⟨t, ht, rfl⟩, k, rfl⟩
  obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B s hB
  have k0 : k = 0 := R.zero t ht k hz
  subst k0
  rw [Int.cast_zero, zero_mul, add_zero] at hz re ⊢
  exact R.reach hI.2.2.2.1 hz re ht

end IGBlueprint.E3
