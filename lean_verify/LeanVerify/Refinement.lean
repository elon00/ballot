import LeanVerify.Correctness
namespace LeanVerify
def ballotInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (ballotMint ballotInit 2 (2 * ballotUnitCostWei)).isSome = true := by decide
example : ballotMint { ballotInit with locked := 2 } 1 ballotUnitCostWei = none := by decide
example : ballotAcceptOwner ballotInit 0 = none := by decide
end LeanVerify
