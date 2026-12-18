"""Rebuild all new results and their dependencies, then check the complete inventory."""
import check_extension as checker
if __name__ == "__main__":
    checker.AUDIT="T35BridgeAudit"
    checker.main()
