import IGBlueprint.Lib.N28_2ActualPrefixContinuation

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- A recruited helper follows a simple reference interval through
its prescribed cut whenever the first-split rule applies to every
common prefix and the helper's candidate exit is physically clear
of the reference interval. The whole matched helper interval is
fresh by the incoming-history clearance. -/
theorem fresh_prefix_through_cut_of_rule {a b : Passage} {r t u v : ℝ}
    (hrt : r<t) (huv : u<v) (hIa : Icc r t⊆a.I) (hIb : Icc u v⊆b.I)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hca : OrdConnected a.I) (hcb : OrdConnected b.I)
    (hia : InjOn a.pos (Icc r t))
    (hla : ∀ x∈Icc r t,a.localArc x) (hlb : ∀ y∈Icc u v,b.localArc y)
    (hStart : ∃ x∈Ioo r t,∃ y∈Ioo u v,a.piece r x=b.piece u y)
    (hFresh : b.fresh u) (hClear : Disjoint (b.earlier u) (a.pos '' Ioc r t))
    (hExit : b.pos v∉a.pos '' Icc r t)
    (hNext : ∀ x∈Ioo r t,∀ y∈Ioo u v,a.piece r x=b.piece u y →
      a.pairedAt b x y → b.fresh y → a.sameIn b x y → a.sameOut b x y) :
    ∃ w∈Ioo u v,a.piece r t=b.piece u w ∧ b.freshInterval u w := by
  have hNext' (x : ℝ) (hx : x∈Ioo r t) (y : ℝ) (hy : y∈Ioo u v)
      (hEq : a.piece r x=b.piece u y) (hPos : a.pos x=b.pos y)
      (hIn : a.sameIn b x y) : a.sameOut b x y := by
    have hXa := Icc_subset_Icc_right hx.2.le (a:=r)
    have hYb := Icc_subset_Icc_right hy.2.le (a:=u)
    have hBi := matched_prefix_injective hx.1 hy.1 (ha.mono (hXa.trans hIa))
      (hb.mono (hYb.trans hIb)) (hia.mono hXa) (fun z hz=>hlb z (hYb hz)) hEq
    have hF := freshInterval_after_matched_cut hx.1 hy.1 (ha.mono (hXa.trans hIa))
      (hb.mono (hYb.trans hIb)) (hYb.trans hIb) hBi (fun z hz=>hlb z (hYb hz))
      hFresh hEq (hClear.mono_right (image_mono (Ioc_subset_Ioc_right hx.2.le)))
    exact hNext x hx y hy hEq ⟨hla x (Ioo_subset_Icc_self hx),hlb y (Ioo_subset_Icc_self hy),hPos⟩
      (hF.2.2 y ⟨hy.1.le,le_rfl⟩) hIn
  obtain ⟨x,hx,y,hy,hEnd,hEq⟩ := actual_prefix_continuation hrt huv hIa hIb ha hb hca hcb hia hla hlb hStart hNext'
  have hXa := Icc_subset_Icc_right hx.2 (a:=r)
  have hYb := Icc_subset_Icc_right hy.2 (a:=u)
  have hPos : a.pos x=b.pos y := by
    have hh := congrArg Curve.finish hEq
    rw [intervalRaw_piece a hx.1.le (ha.mono (hXa.trans hIa)),
      intervalRaw_piece b hy.1.le (hb.mono (hYb.trans hIb)),finish_ofRaw,finish_ofRaw] at hh
    exact OnePoint.coe_injective (by simpa [intervalRaw,intervalTime] using hh)
  have hyv : y<v := lt_of_le_of_ne hy.2 (fun he=>hExit ⟨x,⟨hx.1.le,hx.2⟩,he ▸ hPos⟩)
  have hxt : x=t := hEnd.resolve_right hyv.ne
  subst x
  have hBi := matched_prefix_injective hrt hy.1 (ha.mono hIa) (hb.mono (hYb.trans hIb)) hia
    (fun z hz=>hlb z (hYb hz)) hEq
  exact ⟨y,⟨hy.1,hyv⟩,hEq,freshInterval_after_matched_cut hrt hy.1 (ha.mono hIa)
    (hb.mono (hYb.trans hIb)) (hYb.trans hIb) hBi (fun z hz=>hlb z (hYb hz)) hFresh hEq hClear⟩

/-- A recruited helper follows a simple reference interval through
its prescribed cut whenever the first-split rule applies to every
common prefix and the helper's candidate exit is physically clear
of the reference interval. The whole matched helper interval is
fresh by the incoming-history clearance. -/
theorem fresh_prefix_through_cut {a b : Passage} {r t u v : ℝ}
    (hrt : r<t) (huv : u<v) (hIa : Icc r t⊆a.I) (hIb : Icc u v⊆b.I)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hca : OrdConnected a.I) (hcb : OrdConnected b.I)
    (hia : InjOn a.pos (Icc r t))
    (hla : ∀ x∈Icc r t,a.localArc x) (hlb : ∀ y∈Icc u v,b.localArc y)
    (hStart : ∃ x∈Ioo r t,∃ y∈Ioo u v,a.piece r x=b.piece u y)
    (hFresh : b.fresh u) (hClear : Disjoint (b.earlier u) (a.pos '' Ioc r t))
    (hExit : b.pos v∉a.pos '' Icc r t)
    (hNext : ∀ x∈Ioo r t,∀ y∈Ioo u v,a.piece r x=b.piece u y →
      a.freshAt b x y → a.sameIn b x y → a.sameOut b x y)
    (haFresh : ∀ x∈Ioo r t,a.fresh x) :
    ∃ w∈Ioo u v,a.piece r t=b.piece u w ∧ b.freshInterval u w := by
  exact fresh_prefix_through_cut_of_rule hrt huv hIa hIb ha hb hca hcb hia hla hlb hStart hFresh hClear hExit
    (fun x hx y hy he hPair hbFresh hIn=>hNext x hx y hy he ⟨haFresh x hx,hbFresh,hPair.2.2⟩ hIn)

end IGBlueprint.Lib.N28_2
