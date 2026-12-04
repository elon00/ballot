import LeanVerify.Invariants
namespace LeanVerify
theorem ballot_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : ballotMint st amt val = none := by
  simp [ballotMint, hLock]

theorem ballot_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * ballotUnitCostWei) : ballotMint st amt val = none := by
  unfold ballotMint
  simp [Nat.not_le_of_lt hUnder]

theorem ballot_zero_owner_rejected (st : ContractState) :
    ballotAcceptOwner st 0 = none := by
  simp [ballotAcceptOwner]
end LeanVerify
