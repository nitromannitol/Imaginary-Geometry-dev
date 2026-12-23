import IGBlueprint.Lib.N27_5FinFresh
import IGBlueprint.Lib.N28_2FinHelp
import IGBlueprint.S27ArrivalData

/-!
# Node 27.3, piece K9: from a contact with a matched exit to a confined helper

`confined_of_contact`: a first contact of the helper with the stopped receiver at a fresh visit, a common
piece after it, and persistence give `Passage.confinedHelper`. `fresh_beyond`: a fresh interval can be made
longer at its end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_3K9

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_5Fin (exists_freshInterval fresh_mem)

variable {U : Window} {z z' : ℂ} {γ γ' : Ray} {k θ r u v T s t : ℝ} {O : Set ℂ}

theorem fresh_beyond {a : Passage} (pa : IsPath a) (h : a.freshInterval r v) :
    ∃ w > v, ∀ T ∈ Ioo v w, a.freshInterval r T := by
  obtain ⟨p, q, h1, h2, h3, -, hf⟩ := exists_freshInterval pa (h.2.2 v ⟨h.1.le, le_rfl⟩)
    h.1 (show v < v + 1 by linarith)
  refine ⟨q, h3, fun T hT => ⟨h.1.trans hT.1, fun y hy => ?_, fun y hy => ?_⟩⟩
  · rcases le_total y v with h4 | h4
    · exact h.2.1 ⟨hy.1, h4⟩
    · exact hf.2.1 ⟨by linarith, by linarith [hy.2, hT.2]⟩
  · rcases le_total y v with h4 | h4
    · exact h.2.2 y ⟨hy.1, h4⟩
    · exact hf.2.2 y ⟨by linarith, by linarith [hy.2, hT.2]⟩

theorem confined_of_contact (hf : Fine (around U z) γ) (hf' : Fine (around U z') γ')
    (hfr : (Passage.ray U z γ k θ).freshInterval r v) (hs : s ∈ Ioo r u) (huv : u < v) (hvT : v ≤ T)
    (hc : (Passage.ray U z γ k θ).firstAt (Passage.ray U z' γ' k θ) T s t)
    (hO : (Passage.ray U z' γ' k θ).earlier t ⊆ O) (hz : z ∉ (Passage.ray U z' γ' k θ).earlier t)
    (hz' : ∀ y ∈ (Passage.ray U z γ k θ).I, y ≤ T → (Passage.ray U z γ k θ).pos y ≠ z')
    (hout : (Passage.ray U z γ k θ).matchedOut (Passage.ray U z' γ' k θ) k s t)
    (per : ∀ s t, (Passage.ray U z γ k θ).freshAt (Passage.ray U z' γ' k θ) s t →
      (Passage.ray U z γ k θ).matchedIn (Passage.ray U z' γ' k θ) k s t →
        (Passage.ray U z γ k θ).matchedOut (Passage.ray U z' γ' k θ) k s t) :
    (Passage.ray U z γ k θ).confinedHelper (Passage.ray U z' γ' k θ) k r u v O := by
  set a := Passage.ray U z γ k θ with ha
  set b := Passage.ray U z' γ' k θ with hb
  have pa : IsPath a := hf.isPath
  have pb : IsPath b := hf'.isPath
  obtain ⟨-, -, -, hbt, hst, hdis⟩ := hc
  have ht : t ∈ b.I := fresh_mem hbt
  have hsv : s < v := hs.2.trans huv
  have hsub : Icc s v ⊆ Icc r v := Icc_subset_Icc hs.1.le le_rfl
  have hI : Icc s v ⊆ a.I := hsub.trans hfr.2.1
  have hsI : s ∈ a.I := hI ⟨le_rfl, hsv.le⟩
  have hvI : v ∈ a.I := hI ⟨hsv.le, le_rfl⟩
  have ia : InjOn a.pos (Icc s v) := (injOn_fresh hfr).mono hsub
  have ca : ContinuousOn a.pos (Icc s v) := pa.contIcc hsI hvI
  obtain ⟨m, hm, σ, h0, hσ⟩ := (matchedOut_iff pa pb hsI ht).1 hout
  -- the first piece ends at a live time of the helper
  obtain ⟨dc, hdc, hcI, -⟩ := pb.arc _ ht
  obtain ⟨m', hm', -, hm2⟩ := (show Fol a.pos b.pos s m σ from ⟨hσ.cont, hσ.mono, hσ.pos⟩).short
    hm hdc
  set q := min m' v with hq
  have hxq : s < q := lt_min hm'.1 hsv
  have hσq : Track a b k s q σ := hσ.mono' le_rfl ((min_le_left _ _).trans hm'.2)
  have hqI : σ q ∈ b.I := by
    refine hcI ⟨by linarith [hσq.lt hxq], le_trans ?_ (h0 ▸ hm2)⟩
    exact (hσ.mono' le_rfl hm'.2).mono.monotoneOn ⟨hxq.le, min_le_left _ _⟩ ⟨hm'.1.le, le_rfl⟩
      (min_le_left _ _)
  -- the later arc of the receiver misses the past of the helper
  have off : ∀ y ∈ Ioc s v, a.pos y ∉ b.earlier t := by
    intro y hy he
    have hyI : y ∈ a.I := hI ⟨hy.1.le, hy.2⟩
    rcases hf'.earlier_subset (p := .flow k 0 0) (θ := θ) (j := 0) ht he with h1 | ⟨w, hw, h1⟩
    · exact hz' y hyI (hy.2.trans hvT) h1
    · have hw : w ≤ t := hw
      have h1 : b.pos w = a.pos y := h1
      rcases hw.lt_or_eq with h2 | rfl
      · exact disjoint_left.1 hdis ⟨w, ⟨low_alive ht hw, h2⟩, h1⟩ ⟨y, ⟨hyI, hy.2.trans hvT⟩, rfl⟩
      · have h3 := ia ⟨le_rfl, hsv.le⟩ ⟨hy.1.le, hy.2⟩ (hst.trans h1)
        exact hy.1.ne h3
  have fr : ∀ y ∈ Ioc s v, ∀ τ : ℝ → ℝ, τ s = σ s → Track a b k s y τ → τ y ∈ b.I → b.fresh (τ y) := by
    intro y hy τ hτ hty hyI
    have hlt : t < τ y := h0 ▸ hτ ▸ hty.lt hy.1
    refine fresh_of pb hlt ht hyI ?_ ?_
    · rw [← h0, ← hτ]; exact hty.injOn hy.1.le (ia.mono (Icc_subset_Icc le_rfl hy.2))
    · rw [hty.pos y ⟨hy.1.le, le_rfl⟩]; exact off y hy
  have hU : a.pos '' Icc s v ⊆ points U := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hf.walks.pos_mem (hI hy)
    rw [ha]
    show (Passage.fromRay U z γ (.flow k 0 0) θ 0).pos y ∈ _
    rw [hf.pos_eq (hI hy)]
    exact (points_around' U z).1 h1
  obtain ⟨τ, hτ, hτσ, hτI⟩ := propagate hxq (min_le_right _ _) pa hsI hvI ia pb hσq hqI
    (fun y hy τ h1 h4 => hf'.stay (hxq.trans hy.1) h4 (by rw [h1, h0]; exact ht)
      (ca.mono (Icc_subset_Icc le_rfl hy.2)) ((image_mono (Icc_subset_Icc le_rfl hy.2)).trans hU))
    (fun y hy τ h1 h4 h5 => by
      have hyx : s < y := hxq.trans_le hy.1
      have hyI : y ∈ Icc s v := ⟨hyx.le, hy.2.le⟩
      refine per y _ ⟨hfr.2.2 y (hsub hyI), fr y ⟨hyx, hy.2.le⟩ τ h1 h4 h5,
        (h4.pos y ⟨hyx.le, le_rfl⟩).symm⟩ ?_
      exact (matchedIn_iff pa pb (hI hyI) h5).2 ⟨s, hyx, τ, rfl, h4⟩)
  have hτs : τ s = t := (hτσ ⟨le_rfl, hxq.le⟩).trans h0
  have hlt : t < τ v := hτs ▸ hτ.lt hsv
  have hTI : Icc t (τ v) ⊆ b.I := pb.ord.out ht hτI
  refine ⟨s, hs, t, ht, τ v, hτI, hlt, hO, ?_, ⟨hlt, hTI, fun w hw => ?_⟩, ?_⟩
  · have := hτ.agreesOn hsv ca (hτs ▸ pb.contIcc ht hτI) ia
    rwa [hτs] at this
  · rw [← hτs, ← hτ.image hsv.le] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    rcases hy.1.eq_or_lt with rfl | h1
    · rw [hτs]; exact hbt
    · exact fr y ⟨h1, hy.2⟩ τ (hτs.trans h0.symm) (hτ.mono' le_rfl hy.2)
        (hTI ⟨hτs ▸ (hτ.maps hy).1, (hτ.maps hy).2⟩)
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ he
    rcases hf.earlier_subset (p := .flow k 0 0) (θ := θ) (j := 0) hvI he with h1 | ⟨y, hy, h1⟩
    · refine hz ?_
      rw [← show b.pos w = z from h1]
      exact subset_closure ⟨w, ⟨hw1, (show w < t from hw2).le⟩, rfl⟩
    · exact disjoint_left.1 hdis ⟨w, ⟨hw1, hw2⟩, rfl⟩
        ⟨y, ⟨low_alive hvI hy, le_trans hy hvT⟩, h1⟩

end IGBlueprint.Lib.N27_3K9
